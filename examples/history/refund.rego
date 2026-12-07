package refunds

import rego.v1

# A refund needs a prior approval for that refund whose amount covers it, and
# the refunded account must have been authorized for the approving customer
# before that approval.
#
# Events are named records:
#   {"action": "authorize", "customer_id", "account_id"}
#   {"action": "approve",   "refund_id", "customer_id", "approved_amount"}
#   {"action": "refund",    "refund_id", "account_id", "amount",
#                           "customer_id", "approved_amount"}
#
# Tail variables must be bound by the request at the same field, and comparisons
# are only == and !=. So the refund carries a witness, the customer_id and
# approved_amount of the approval it relies on; any witness the rule accepts is
# a real approval, so the caller may choose it freely. Coverage is checked on the
# request itself; input is the staged refund record.

approved_after_authorization := history.require(
	{
		"action": "refund",
		"refund_id": r,
		"account_id": acc,
		"customer_id": c,
		"approved_amount": a,
	},
	[
		any,
		{action == "authorize", customer_id == c, account_id == acc},
		any,
		{action == "approve", refund_id == r, customer_id == c, approved_amount == a},
		any,
	],
)

default allow := false

allow if {
	input.action == "refund"
	input.amount <= input.approved_amount
	approved_after_authorization
}
