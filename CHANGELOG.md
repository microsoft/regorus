# Changelog
All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- Compile runtime-evaluated defaults for RVM complete rules and functions. Non-literal defaults run as fallbacks after ordinary definitions and `else` branches do not produce a value, using runtime policy context rather than compile-time evaluation.
- Support indexed rule defaults as per-key object merges: all indexed defaults contribute their keys, missing keys are filled, and ordinary object values are preserved.

### Changed

- *(parser)* [**breaking**] Reject direct negated assignment (`not x := value`) and negated unification (`not x = value`), including previously accepted OPA-compatible policies. For negated equality, migrate `not input.kind = "Pod"` to `not input.kind == "Pod"`. Positive bindings inside nested comprehensions and `every` bodies remain supported. See the [grammar restriction](docs/grammar.md).
- [**breaking**] `RuleInfo` exposes optional `default_entry_point` and `default_is_indexed` metadata for dynamic and per-key defaults. These are public fields, so downstream Rust code constructing `RuleInfo` with struct literals must initialize them; constructors provide defaults. Programs without runtime or indexed defaults retain binary version 6 and flat JSON; programs with either use binary version 7 and a versioned JSON envelope. Current readers accept v6/v7 binaries and legacy flat JSON. Binary versions 1–5 deserialize as partial programs; automatic recompilation from partial artifacts is not implemented, so rebuild from policy sources when recompilation is required.

### Fixed

- *(value)* Reject array indices that overflow the target pointer width instead of truncating them; numeric object keys retain exact number semantics.
- *(explain)* Partial evaluation preserves chained-index short-circuiting after undefined paths without reading unreachable invalid key registers.
- *(rvm)* Package values such as `data.pkg` omit undefined rules and include subpackages that have no rules (as `{}`), matching OPA and the interpreter.
- *(rvm)* Loading a replacement program cancels suspended execution and clears evaluation-local caches and invocation identities, including without a configured memory budget.
- *(explain)* Undefined-argument function calls do not report invocation or cache-use events for non-function targets in malformed bytecode.
- *(explain)* Check execution deadlines between package providers warmed by direct rule references or evaluated from default-only rules.

## [0.15.0](https://github.com/microsoft/regorus/compare/regorus-v0.14.1...regorus-v0.15.0) - 2026-11-07

### Added

- *(sprintf)* support full %q format specifications ([#810](https://github.com/microsoft/regorus/pull/810))
- *(azure_policy)* parse alias paths with a quote-aware bracket grammar ([#894](https://github.com/microsoft/regorus/pull/894))
- *(explain)* make explanation attribution contracts explicit ([#896](https://github.com/microsoft/regorus/pull/896))
- *(azure_policy)* resolve dynamic tag field paths like literal tag fields ([#889](https://github.com/microsoft/regorus/pull/889))

### Fixed

- prevent builtin and alias parsing panics ([#921](https://github.com/microsoft/regorus/pull/921))
- *(sprintf)* check memory before BigInt decimal conversion ([#907](https://github.com/microsoft/regorus/pull/907))
- *(rvm)* reject malformed compiled program blobs ([#847](https://github.com/microsoft/regorus/pull/847))
- *(builtins)* align strings.count with OPA match semantics ([#796](https://github.com/microsoft/regorus/pull/796))
- *(builtins)* harden numbers.range_step validation and allocation ([#801](https://github.com/microsoft/regorus/pull/801))
- *(rvm)* bind every key and value for the whole quantifier body ([#895](https://github.com/microsoft/regorus/pull/895))
- *(rvm)* correct source spans for multi-module programs, some-in patterns and object literals ([#892](https://github.com/microsoft/regorus/pull/892))
- *(azure_policy)* bind count bracket-suffix paths to the current element ([#890](https://github.com/microsoft/regorus/pull/890))

### Other

- Harden core boundaries and avoid repeated comprehension parsing ([#924](https://github.com/microsoft/regorus/pull/924))
- Restore value equality shortcuts and preserve fallible serialization errors ([#927](https://github.com/microsoft/regorus/pull/927))
- Bound parser recursion across nested terms and every bodies ([#922](https://github.com/microsoft/regorus/pull/922))
- Harden timed value traversal and serialization resource errors ([#920](https://github.com/microsoft/regorus/pull/920))
- Remove external-body from float comparison ([#901](https://github.com/microsoft/regorus/pull/901))
- *(deps)* bump the rust-dependencies group across 2 directories with 3 updates ([#910](https://github.com/microsoft/regorus/pull/910))
- *(readme)* highlight RVM performance on Cedar benchmarks ([#918](https://github.com/microsoft/regorus/pull/918))
- Check RVM execution deadlines inside comparisons ([#917](https://github.com/microsoft/regorus/pull/917))
- Serialize host-await FFI arguments as compact JSON ([#884](https://github.com/microsoft/regorus/pull/884))
- Bound RVM native rule-call depth with per-VM configuration ([#913](https://github.com/microsoft/regorus/pull/913))
- *(deps)* bump the github-actions group with 2 updates ([#911](https://github.com/microsoft/regorus/pull/911))
- Document URL query escaping differences from OPA ([#903](https://github.com/microsoft/regorus/pull/903))
- Fix boolean sprintf output ([#902](https://github.com/microsoft/regorus/pull/902))
- Fix RVM missing-field rule and comprehension yields ([#887](https://github.com/microsoft/regorus/pull/887))
- Fix RVM keyed membership to check the requested pair ([#905](https://github.com/microsoft/regorus/pull/905))
- Fix scalar URL query decoding ([#904](https://github.com/microsoft/regorus/pull/904))
- *(azure_policy)* pin numeric subscripts on objects as missing fields ([#899](https://github.com/microsoft/regorus/pull/899))
- isolate shared-state FFI tests and stabilize rand.intn assertions ([#786](https://github.com/microsoft/regorus/pull/786))
- *(azure_policy)* enable quoted-wildcard-key count prefix cases ([#893](https://github.com/microsoft/regorus/pull/893))

## [0.14.1](https://github.com/microsoft/regorus/compare/regorus-v0.14.0...regorus-v0.14.1) - 2026-11-02

### Added

- *(explain)* add explanation report types and settings ([#876](https://github.com/microsoft/regorus/pull/876))
- add default-off `explanations` cargo feature ([#873](https://github.com/microsoft/regorus/pull/873))

### Fixed

- *(number)* make equality and ordering exact ([#846](https://github.com/microsoft/regorus/pull/846))
- *(azure_policy)* quote-aware [*] detection in field paths ([#875](https://github.com/microsoft/regorus/pull/875))
- *(azure_policy)* trim whitespace around bracket tag names ([#877](https://github.com/microsoft/regorus/pull/877))
- *(azure_policy)* keep value-count names out of field() resolution ([#874](https://github.com/microsoft/regorus/pull/874))
- *(azure_policy)* support double-quoted tag keys and reject empty tag names ([#872](https://github.com/microsoft/regorus/pull/872))
- *(azure_policy)* scope count field bindings to their resource ([#870](https://github.com/microsoft/regorus/pull/870))
- *(azure_policy)* collect nested wildcards below a count-bound prefix ([#871](https://github.com/microsoft/regorus/pull/871))
- *(azure_policy)* index only all-digit subscripts and saturate overflow ([#869](https://github.com/microsoft/regorus/pull/869))

### Security

- Updated the build-tool-only `zip` dependency from 9.0.4 to 9.1.3 to address [CVE-2026-115905 / GHSA-m665-v7pm-7grj](https://github.com/advisories/GHSA-m665-v7pm-7grj) ([#881](https://github.com/microsoft/regorus/pull/881)). Regorus's policy evaluation runtime is unaffected; its build tooling does not use the affected streaming-extraction workflow.

### Other

- add shared explanation corpus ([#885](https://github.com/microsoft/regorus/pull/885))
- *(deps)* bump the github-actions group across 1 directory with 9 updates ([#880](https://github.com/microsoft/regorus/pull/880))
- *(deps)* bump the rust-dependencies group across 6 directories with 12 updates ([#881](https://github.com/microsoft/regorus/pull/881))

## [0.14.0](https://github.com/microsoft/regorus/compare/regorus-v0.13.0...regorus-v0.14.0) - 2026-10-27

### Added

- *(compiler)* [**breaking**] support fixed-arity host-await builtins ([#857](https://github.com/microsoft/regorus/pull/857))
- *(bindings)* expose compiled program builtin names ([#853](https://github.com/microsoft/regorus/pull/853))

### Fixed

- *(number)* reject non-finite arithmetic results ([#845](https://github.com/microsoft/regorus/pull/845))
- *(engine)* keep query loop hoisting out of the shared compiled policy ([#849](https://github.com/microsoft/regorus/pull/849))
- *(rvm)* stop after compiling the final hoisted output loop ([#850](https://github.com/microsoft/regorus/pull/850))
- *(number)* reject non-finite values at supported ingress boundaries ([#840](https://github.com/microsoft/regorus/pull/840))
- *(rvm)* omit undefined values from set accumulation ([#841](https://github.com/microsoft/regorus/pull/841))

### Other

- Fix ARM function naming in arity errors and enhance compile-error tests ([#867](https://github.com/microsoft/regorus/pull/867))
- Fix handling of quoted digit path segments in Azure Policy ([#866](https://github.com/microsoft/regorus/pull/866))
- Enhance Azure Policy tests for evaluation errors and short circuits ([#865](https://github.com/microsoft/regorus/pull/865))
- Preserve memory budgets across suspendable execution ([#830](https://github.com/microsoft/regorus/pull/830))
- fix dependency audits and vulnerable zip dependency ([#844](https://github.com/microsoft/regorus/pull/844))
- *(deps)* bump the github-actions group with 7 updates ([#839](https://github.com/microsoft/regorus/pull/839))

### Added

- Expose compiled RVM builtin names through the C FFI and `Program.GetBuiltinNames()` in C#.

### Changed

- [**breaking**] Registered RVM HostAwait builtins now require a declared input arity and pass new calls to host handlers as ordered arrays; host responses remain unwrapped. The C# `HostAwaitBuiltin(string)` constructor was removed, a source and CLR binary break, and public Rust `Compiler::alloc_register` now returns `Result<Register, SpannedCompilerError>`; the registered-builtin API signature is unchanged. Explicit `__builtin_host_await` calls and previously compiled programs keep their raw payloads, which may themselves be arrays and cannot be identified by shape. Deploy a matching program/handler/native/managed bundle or provide application-owned legacy routing; no runtime handshake or universal compatibility handler is provided. New managed code with an older size-aware native library may have its count ignored and is unsupported. Roll back the matching prior package/handler/program bundle together.
- [**breaking**] Float-promoting arithmetic now raises `numeric overflow in <operation>` instead of producing NaN or infinity, regardless of strict-builtin-error mode. Unlike OPA's wide-exponent arithmetic, finite results outside the binary64 range are rejected.

## [0.13.0](https://github.com/microsoft/regorus/compare/regorus-v0.12.0...regorus-v0.13.0) - 2026-10-14

### Changed

- Package and import paths are now limited to 32 components. Previously accepted longer paths are rejected, making this a breaking release for the `0.12.x` compatibility line.
- Rule lookups and compilation entrypoints use canonical paths that preserve literal namespace components. For `package graph["1.0.0"]`, use `data.graph["1.0.0"].deny`, not the flattened package-metadata string `data.graph.1.0.0.deny`.

### Added

- Add source-scoped, nonexecuting rule-declaration detection through `HasDeclaredRuleRootedAt` in Rust, FFI, and C#, including dotted-prefix matching and load-time parser context preservation ([#826](https://github.com/microsoft/regorus/pull/826))
- expose lossless package components ([#834](https://github.com/microsoft/regorus/pull/834))
- *(sprintf)* support Go-compatible %q for strings ([#809](https://github.com/microsoft/regorus/pull/809))
- *(csharp)* expose RVM instruction budget setter ([#811](https://github.com/microsoft/regorus/pull/811))
- *(compiler)* FFI and C# bindings for RVM, incl. host-await built-ins ([#672](https://github.com/microsoft/regorus/pull/672))

### Fixed

- preserve literal namespace components across evaluation paths ([#827](https://github.com/microsoft/regorus/pull/827))
- *(rego)* schedule comprehensions in rule outputs ([#825](https://github.com/microsoft/regorus/pull/825))
- disambiguate prior rule file labels ([#824](https://github.com/microsoft/regorus/pull/824))
- keep prior rule locations in concise conflict diagnostics ([#820](https://github.com/microsoft/regorus/pull/820))
- Rule-conflict diagnostics now retain the current source envelope and identify the previous rule by file, line, and column without nesting a second diagnostic; literal percent, CR, and LF characters in the previous file label are percent-encoded. RVM conflict result semantics are unchanged.
- Suspendable RVM budgets remain immutable across host-await resumes, include native resume parsing and immediate result serialization, and leave malformed JSON syntax/EOF retryable; independent unbudgeted VM calls do not inherit a caller's account, and run-to-completion thread-baseline behavior remains unchanged.

### Other

- *(deps)* bump the github-actions group across 1 directory with 5 updates ([#828](https://github.com/microsoft/regorus/pull/828))
- *(deps)* bump the rust-dependencies group across 6 directories with 13 updates ([#832](https://github.com/microsoft/regorus/pull/832))
- *(deps)* bump the github-actions group with 3 updates ([#822](https://github.com/microsoft/regorus/pull/822))
- *(deps)* bump the github-actions group with 5 updates ([#818](https://github.com/microsoft/regorus/pull/818))
- *(deps)* bump the rust-dependencies group across 5 directories with 5 updates ([#813](https://github.com/microsoft/regorus/pull/813))
- *(deps)* bump MarcoIeni/release-plz-action in the github-actions group ([#814](https://github.com/microsoft/regorus/pull/814))
- *(deps)* bump the github-actions group with 4 updates ([#807](https://github.com/microsoft/regorus/pull/807))
- *(deps)* bump the rust-dependencies group across 5 directories with 9 updates ([#808](https://github.com/microsoft/regorus/pull/808))

## [0.12.0](https://github.com/microsoft/regorus/compare/regorus-v0.11.0...regorus-v0.12.0) - 2026-09-01

### Added

- *(value)* Frozen object storage (boxed-slice) for compact parsed objects ([#787](https://github.com/microsoft/regorus/pull/787))
- json.patch builtin with Rego set support + partial-rule multi-body fix (picks up #442) ([#776](https://github.com/microsoft/regorus/pull/776))
- Support Verus verification ([#759](https://github.com/microsoft/regorus/pull/759))

### Fixed

- Prevent panic by `Number::modulo` ([#773](https://github.com/microsoft/regorus/pull/773))
- Handle i64::MIN / -1 special case
- *(interpreter,rvm)* resolve function calls through import aliases ([#769](https://github.com/microsoft/regorus/pull/769))

### Other

- Add per-execution memory budgets to RVM ([#792](https://github.com/microsoft/regorus/pull/792))
- Verify `Number` with Verus ([#774](https://github.com/microsoft/regorus/pull/774))
- *(deps)* bump the github-actions group with 3 updates ([#793](https://github.com/microsoft/regorus/pull/793))
- Fix potential underflow in bigint_to_scientific ([#791](https://github.com/microsoft/regorus/pull/791))
- *(deps)* migrate from serde_yaml to yaml_serde ([#790](https://github.com/microsoft/regorus/pull/790))
- *(value)* migrate Array storage abstraction ([#785](https://github.com/microsoft/regorus/pull/785))
- *(deps)* bump the github-actions group across 1 directory with 4 updates ([#783](https://github.com/microsoft/regorus/pull/783))
- Pin GitHub Actions to full-length commit SHAs ([#777](https://github.com/microsoft/regorus/pull/777))
- *(value)* migrate Value::Set to Set storage abstraction ([#778](https://github.com/microsoft/regorus/pull/778))
- *(deps)* bump the rust-dependencies group across 5 directories with 10 updates ([#784](https://github.com/microsoft/regorus/pull/784))
- *(deps)* bump the github-actions group with 4 updates ([#779](https://github.com/microsoft/regorus/pull/779))
- *(deps)* bump the github-actions group across 1 directory with 11 updates ([#763](https://github.com/microsoft/regorus/pull/763))
- *(deps)* bump the rust-dependencies group across 6 directories with 6 updates ([#768](https://github.com/microsoft/regorus/pull/768))
- Handle `i32::MIN` in `Number::two_pow` and `Number::ten_pow` ([#771](https://github.com/microsoft/regorus/pull/771))

### Added

- *(rvm)* add opt-in per-execution memory budgets for run-to-completion evaluation, including typed Rust and binding errors ([#792](https://github.com/microsoft/regorus/pull/792))

## [0.11.0](https://github.com/microsoft/regorus/compare/regorus-v0.10.1...regorus-v0.11.0) - 2026-07-21

### Added

- *(compiler)* support registered host-await builtins for natural function call syntax ([#667](https://github.com/microsoft/regorus/pull/667))
- *(value)* introduce Set storage abstraction ([#740](https://github.com/microsoft/regorus/pull/740))

### Fixed

- *(rvm)* assert every-quantifier results so failing cases don't pass ([#765](https://github.com/microsoft/regorus/pull/765))
- `Engine::add_data` now deep-merges nested data documents instead of only merging top-level keys. Adding `{ "a": { "x": 1 } }` followed by `{ "a": { "y": 2 } }` now yields `{ "a": { "x": 1, "y": 2 } }` (matching OPA's data-document merge). Nested sets under a shared key are unioned. Only genuine leaf conflicts (the same path holding two different values) are reported as errors. ([#760](https://github.com/microsoft/regorus/pull/760))
- A zero-arg function producing two different complete values (e.g. `f() := { "a": 1 }` and `f() := { "b": 2 }`) is now reported as a conflict, matching OPA's complete-rule semantics, instead of silently combining the outputs.

### Security

- `Engine::add_data` now rejects data nested beyond 128 levels instead of risking a stack overflow on adversarially deep input.

### Other

- *(deps)* bump the rust-dependencies group across 5 directories with 11 updates ([#764](https://github.com/microsoft/regorus/pull/764))
- Expand keyword-in-ref coverage for complex parser edge cases (interpreter + RVM) ([#744](https://github.com/microsoft/regorus/pull/744))
- *(deps)* bump the rust-dependencies group across 5 directories with 4 updates ([#754](https://github.com/microsoft/regorus/pull/754))
- *(deps)* bump the rust-dependencies group across 5 directories with 6 updates ([#750](https://github.com/microsoft/regorus/pull/750))
- *(value)* migrate Value::Object to Object storage abstraction ([#736](https://github.com/microsoft/regorus/pull/736))
- normalize path separators in folder filter on Windows ([#742](https://github.com/microsoft/regorus/pull/742))
- Introduce Object storage abstraction ([#735](https://github.com/microsoft/regorus/pull/735))
- *(rvm)* add debug-mode invariant assertions ([#737](https://github.com/microsoft/regorus/pull/737))
- *(deps)* bump the rust-dependencies group across 5 directories with 5 updates ([#734](https://github.com/microsoft/regorus/pull/734))

## [0.10.1](https://github.com/microsoft/regorus/compare/regorus-v0.10.0...regorus-v0.10.1) - 2026-05-22

### Fixed

- *(ffi)* eliminate aliasing UB + add Azure Policy JSON compilation FFI ([#727](https://github.com/microsoft/regorus/pull/727))
- *(interpreter,rvm)* correct partial object rule iteration and classification ([#718](https://github.com/microsoft/regorus/pull/718))
- *(copilot)* robust diff computation for cloud agent environments ([#709](https://github.com/microsoft/regorus/pull/709))

### Other

- *(azure_policy)* reduce AliasRegistry allocations via Rc sharing ([#725](https://github.com/microsoft/regorus/pull/725))
- *(normalizer)* use Rc<str> interning to reduce alias resolution allocations ([#726](https://github.com/microsoft/regorus/pull/726))
- *(deps)* bump the rust-dependencies group across 5 directories with 2 updates ([#724](https://github.com/microsoft/regorus/pull/724))
- *(deps)* bump the rust-dependencies group across 5 directories with 4 updates ([#717](https://github.com/microsoft/regorus/pull/717))

## [0.10.0] - 2026-05-05

### Added

- *(copilot)* add multi-agent code review skills (#707)
- *(azure_policy)* test runner, compiler fixes, and example program (#700)
- *(azure-policy)* implement effect compilation and metadata population (#691)
- *(azure-policy)* implement count/count.where compilation (#688)
- *(azure-policy)* implement condition, expression, field, and template dispatch compilation (#686)
- *(azure-policy)* add compiler skeleton with core types and stubs (#674)
- *(rvm)* implement Azure Policy condition evaluation (#661)
- *(rvm)* new instructions and loop semantics for Azure Policy support (#659)
- *(azure-policy)* add policy rule and policy definition parsers (#660)
- add Azure Policy constraint parser (#658)
- *(rvm)* extend program metadata and bump serialization to v6 (#654)
- add Azure Policy core JSON parser and expression parser (#655)
- add Azure Policy AST types (#653)
- *(azure-policy)* add alias normalization and denormalization (#635)
- add Azure Policy builtins with YAML test suite (#630)
- make policy length limits configurable per engine (#624)
- implement add_extension in Python binding (#596)
- *(rbac)* [**breaking**] add Azure RBAC engine, FFI API, and cross-language tests (#577)
- Azure RBAC condition interpreter with builtin evaluation coverage and YAML test suite, including quantifier (ForAnyOfAnyValues/ForAllOfAllValues), datetime (DateTimeEquals), IP (IpInRange), GUID (GuidEquals), list (ListContains), and string (StringEquals) semantics.
- FFI surface for Azure RBAC condition evaluation (see bindings changelog for language-specific wrappers).

### Fixed

- harden regex builtins with compiled-size limit (#705)
- *(ci)* skip mimalloc FFI and disable isolation for Miri (#621)

### Other

- bump version to 0.10.0 across all bindings
- *(deps)* update all Rust dependencies and fix lockfile refresh workflow (#704)
- *(deps)* bump com.google.code.gson:gson (#702)
- *(deps)* bump the github-actions group across 1 directory with 5 updates (#690)
- *(deps)* bump the per-dependency group across 1 directory with 5 updates (#703)
- Make `git rev-parse` in `build.rs` optional with graceful fallback (#701)
- *(azure_policy)* add foundation test cases (#698)
- *(azure_policy)* add end-to-end policy test cases (#699)
- fix rand advisory and harden python CI caching (#675)
- azure-policy parser: allow overriding the column-width limit (#673)
- *(deps)* bump the rust-dependencies group across 5 directories with 6 updates (#671)
- *(deps)* bump ruby/setup-ruby in the github-actions group (#670)
- *(csharp)* prepare NuGet package for nuget.org publishing (#668)
- Fix RVM evaluation of default-only rules (#664)
- *(deps)* bump minitest in /bindings/ruby in the per-dependency group (#656)
- *(deps)* bump the rust-dependencies group across 2 directories with 3 updates (#657)
- consolidate RVM instruction variants and clean up VM internals (#651)
- *(deps)* bump wasm-bindgen-test (#650)
- *(deps)* bump rb_sys in /bindings/ruby in the per-dependency group (#649)
- *(deps)* bump the rust-dependencies group across 3 directories with 4 updates (#647)
- *(deps)* bump the github-actions group across 1 directory with 3 updates (#646)
- *(dependabot)* restore cargo dependency grouping (#645)
- Fix build break (#634)
- *(deps)* bump the rust-dependencies group across 5 directories with 16 updates (#633)
- *(dependabot)* fix cargo config quoting (#632)
- *(dependabot)* fix cargo workspace updates and refresh lockfiles (#629)
- *(deps)* bump rubocop in /bindings/ruby in the per-dependency group (#622)
- *(deps)* bump the github-actions group with 11 updates (#628)
- Consolidate Dependabot, fix #595 (mimalloc + indexmap), add feature-matrix CI (#627)
- RVM compiler & runtime optimizations: caching, instruction fusion, constant hoisting, and correctness fixes (#626)
- Rvm optimizations (#620)
- *(deps)* bump rubocop in /bindings/ruby in the per-dependency group (#618)
- *(ci)* add miri workflow (#581)
- *(ci)* add cargo audit and deny (#580)
- switch binary serialization to postcard (#582)
- *(deps-dev)* bump org.apache.maven.plugins:maven-surefire-plugin (#605)
- *(deps)* bump bytes (#569)
- *(deps)* bump the per-dependency group with 2 updates (#603)
- *(deps)* bump the per-dependency group across 1 directory with 3 updates (#607)
- boolean mapping (#612)
- Bump the per-dependency group with 1 update (#587)
- *(deps)* bump the per-dependency group (#585)
- *(deps)* bump the per-dependency group (#586)
- *(deps-dev)* bump the per-dependency group (#583)
- *(deps)* bump the per-dependency group with 12 updates (#593)
- *(dependabot)* expand coverage and pin workflows (#579)

### Changed
- [**breaking**] Switch RVM binary serialization to postcard, bump the format to v4, and mark v1-3 loads as partial (recompile required).

## [0.9.1](https://github.com/microsoft/regorus/compare/regorus-v0.9.0...regorus-v0.9.1) - 2026-02-06

### Fixed
- Release native C# handles reliably to avoid memory growth ([#571](https://github.com/microsoft/regorus/pull/571)).
- Centralize C# handle gating with a short dispose wait and deferred release to avoid leaks while blocking new calls ([#571](https://github.com/microsoft/regorus/pull/571)).

### Added
- Manual C# memory growth tests for both `using` and finalizer paths ([#571](https://github.com/microsoft/regorus/pull/571)).
- C# test runner options for filtered tests, console logging, and skipping sample apps ([#571](https://github.com/microsoft/regorus/pull/571)).

## [0.5.0](https://github.com/microsoft/regorus/compare/regorus-v0.4.0...regorus-v0.5.0) - 2025-07-08

### Added

- [**breaking**] Indexes for nodes in the AST ([#414](https://github.com/anakrish/regorus/pull/414))
- Updates for Policy Framework ([#405](https://github.com/anakrish/regorus/pull/405))
- Regorus nuget package ([#383](https://github.com/anakrish/regorus/pull/383))

### Fixed

- emit import warning to stderr ([#430](https://github.com/anakrish/regorus/pull/430))
- Clippy warnings ([#424](https://github.com/anakrish/regorus/pull/424))
- Disallow else blocks for set rules ([#403](https://github.com/anakrish/regorus/pull/403))
- [**breaking**] Remove cryptographic builtins ([#396](https://github.com/anakrish/regorus/pull/396))
- [**breaking**] Fix glob.match behavior in presence of : ([#390](https://github.com/anakrish/regorus/pull/390))
- C# EvalRule ([#387](https://github.com/anakrish/regorus/pull/387))

### Other

- Update release-plz action to v0.5.108 ([#431](https://github.com/anakrish/regorus/pull/431))
- Early return for 'some in' statement ([#427](https://github.com/anakrish/regorus/pull/427))
- Support manually generating C# bindings via Github action and add a README ([#423](https://github.com/anakrish/regorus/pull/423))
- Make the bindings/cpp CMake project installable ([#416](https://github.com/anakrish/regorus/pull/416))
- *(deps)* bump clap from 4.5.38 to 4.5.39 ([#415](https://github.com/anakrish/regorus/pull/415))
- *(deps)* Update criterion and other deps ([#412](https://github.com/anakrish/regorus/pull/412))
- Basic benchmarking setup with Criterion ([#408](https://github.com/anakrish/regorus/pull/408))
- Default to Rego v1 in `regorus parse` ([#407](https://github.com/anakrish/regorus/pull/407))
- *(deps)* bump clap from 4.5.37 to 4.5.38 ([#406](https://github.com/anakrish/regorus/pull/406))
- Update dependencies ([#401](https://github.com/anakrish/regorus/pull/401))
- Add C# test examples ([#397](https://github.com/anakrish/regorus/pull/397))
- *(deps)* bump clap from 4.5.35 to 4.5.36 ([#395](https://github.com/anakrish/regorus/pull/395))
- Python binding portability ([#388](https://github.com/anakrish/regorus/pull/388))
- *(deps)* bump clap from 4.5.34 to 4.5.35 ([#389](https://github.com/anakrish/regorus/pull/389))
- Use VersionPrefix and VersionSuffix ([#385](https://github.com/anakrish/regorus/pull/385))
- Check-in Cargo.lock files and lockdown .net ([#384](https://github.com/anakrish/regorus/pull/384))

## [0.4.0](https://github.com/microsoft/regorus/compare/regorus-v0.3.0...regorus-v0.4.0) - 2025-03-14

### Fixed
- [**breaking**] Update ruby json dependency ([#381](https://github.com/microsoft/regorus/pull/381))
- [**breaking**] Remove ring dependency ([#380](https://github.com/microsoft/regorus/pull/380))
- [**breaking**] Remove sha1 dependency ([#379](https://github.com/microsoft/regorus/pull/379))

### Other
- Specify optimization flags ([#378](https://github.com/microsoft/regorus/pull/378))

## [0.3.0](https://github.com/microsoft/regorus/compare/regorus-v0.2.8...regorus-v0.3.0) - 2025-03-10

### Added
- [**breaking**] Update to OPA v1.2.0 ([#373](https://github.com/microsoft/regorus/pull/373))

### Other
- *(deps)* update pyo3 requirement from 0.23.5 to 0.24.0 ([#375](https://github.com/microsoft/regorus/pull/375))
- Update ruby binding deps, ruby gem version 0.2.3 ([#374](https://github.com/microsoft/regorus/pull/374))
- *(deps)* update pyo3 requirement from 0.22.0 to 0.23.5 ([#372](https://github.com/microsoft/regorus/pull/372))
- *(deps)* update rand requirement from 0.8.5 to 0.9.0 ([#370](https://github.com/microsoft/regorus/pull/370))
- *(deps)* update cbindgen requirement from 0.27.0 to 0.28.0 ([#361](https://github.com/microsoft/regorus/pull/361))
- Fix typo in README.md ([#366](https://github.com/microsoft/regorus/pull/366))
- Update dependencies ([#369](https://github.com/microsoft/regorus/pull/369))
- Fix clippy warning for result? ([#362](https://github.com/microsoft/regorus/pull/362))
- *(deps)* update itertools requirement from 0.13.0 to 0.14.0 ([#357](https://github.com/microsoft/regorus/pull/357))
- *(deps)* update jsonschema requirement from 0.26.1 to 0.28.1 ([#356](https://github.com/microsoft/regorus/pull/356))
- resolve anyhow compile errors ([#355](https://github.com/microsoft/regorus/pull/355))
- *(deps)* update prettydiff requirement from 0.7.0 to 0.8.0 ([#348](https://github.com/microsoft/regorus/pull/348))

## [0.2.8](https://github.com/microsoft/regorus/compare/regorus-v0.2.7...regorus-v0.2.8) - 2024-11-06

### Other
- *(deps)* update jsonschema requirement from 0.24.0 to 0.26.1 ([#343](https://github.com/microsoft/regorus/pull/343))
- Update to OPA v0.70.0 ([#341](https://github.com/microsoft/regorus/pull/341))

## [0.2.7](https://github.com/microsoft/regorus/compare/regorus-v0.2.6...regorus-v0.2.7) - 2024-10-22

### Fixed
- docs failing to build ([#334](https://github.com/microsoft/regorus/pull/334))

### Other
- *(deps)* update jsonschema requirement from 0.23.0 to 0.24.0 ([#332](https://github.com/microsoft/regorus/pull/332))
- *(deps)* update jsonschema requirement from 0.22.3 to 0.23.0 ([#331](https://github.com/microsoft/regorus/pull/331))

## [0.2.6](https://github.com/microsoft/regorus/compare/regorus-v0.2.5...regorus-v0.2.6) - 2024-10-09

### Added
- integer conversion functions for Value ([#328](https://github.com/microsoft/regorus/pull/328))

### Other
- update to OPA v0.69.0 ([#327](https://github.com/microsoft/regorus/pull/327))
- *(deps)* update jsonschema requirement from 0.21.0 to 0.22.3 ([#326](https://github.com/microsoft/regorus/pull/326))
- *(deps)* update jsonschema requirement from 0.20.0 to 0.21.0 ([#325](https://github.com/microsoft/regorus/pull/325))
- update to jsonschema 0.20.0 ([#323](https://github.com/microsoft/regorus/pull/323))

## [0.2.5](https://github.com/microsoft/regorus/compare/regorus-v0.2.4...regorus-v0.2.5) - 2024-09-18

### Added
- or keyword ([#315](https://github.com/microsoft/regorus/pull/315))

### Fixed
- Null terminate C# strings in Rust boundary ([#318](https://github.com/microsoft/regorus/pull/318))
- Update readme with correct path to example policy ([#312](https://github.com/microsoft/regorus/pull/312))

### Other
- Update jsonschema requirement from 0.18.0 to 0.19.1 ([#317](https://github.com/microsoft/regorus/pull/317))
- Update chrono-tz requirement from 0.8.5 to 0.10.0 ([#316](https://github.com/microsoft/regorus/pull/316))
- Add tests for builtin strings::lower method ([#313](https://github.com/microsoft/regorus/pull/313))
- Add tests for builtin strings::indexof method ([#311](https://github.com/microsoft/regorus/pull/311))

## [0.2.4](https://github.com/microsoft/regorus/compare/regorus-v0.2.3...regorus-v0.2.4) - 2024-09-04

### Added
- OPA v0.68.0. Engine::set_rego_v1 ([#305](https://github.com/microsoft/regorus/pull/305))

### Fixed
- Handle parsing corner cases ([#309](https://github.com/microsoft/regorus/pull/309))
- Propagate errors encountered in argument evaluation ([#308](https://github.com/microsoft/regorus/pull/308))
- Issues [#302](https://github.com/microsoft/regorus/pull/302), [#303](https://github.com/microsoft/regorus/pull/303) ([#304](https://github.com/microsoft/regorus/pull/304))

## [0.2.3](https://github.com/microsoft/regorus/compare/regorus-v0.2.2...regorus-v0.2.3) - 2024-08-16

### Fixed
- Match OPA behavior for split ([#295](https://github.com/microsoft/regorus/pull/295))
- Merge data to init document ([#293](https://github.com/microsoft/regorus/pull/293))

### Other
- Update cbindgen requirement from 0.26.0 to 0.27.0 ([#296](https://github.com/microsoft/regorus/pull/296))
- Bump rexml in /bindings/ruby in the bundler group across 1 directory ([#294](https://github.com/microsoft/regorus/pull/294))
- Update csbindgen requirement from =1.9.0 to =1.9.3 ([#292](https://github.com/microsoft/regorus/pull/292))

## [0.2.2](https://github.com/microsoft/regorus/compare/regorus-v0.2.1...regorus-v0.2.2) - 2024-07-28

### Added
- Update to opa v0.67.0 ([#286](https://github.com/microsoft/regorus/pull/286))

### Fixed
- Handle aliases in scheduler ([#285](https://github.com/microsoft/regorus/pull/285))

### Other
- Update readme ([#288](https://github.com/microsoft/regorus/pull/288))
- Update binding versions ([#287](https://github.com/microsoft/regorus/pull/287))
- build.rs create hooks dir if not exists ([#283](https://github.com/microsoft/regorus/pull/283))
- add extension_list example ([#281](https://github.com/microsoft/regorus/pull/281))
- Fix build break ([#278](https://github.com/microsoft/regorus/pull/278))
- Update pyo3 requirement from 0.21.0 to 0.22.0 ([#275](https://github.com/microsoft/regorus/pull/275))
- Update to OPA v0.66.0 ([#274](https://github.com/microsoft/regorus/pull/274))

## [0.2.1](https://github.com/microsoft/regorus/compare/regorus-v0.2.0...regorus-v0.2.1) - 2024-06-19

### Added
- get_policies: Way to obtain policy files and content ([#267](https://github.com/microsoft/regorus/pull/267))

### Other
- Fix c,cpp,no-std binding examples ([#272](https://github.com/microsoft/regorus/pull/272))
- Update binding versions for next release ([#270](https://github.com/microsoft/regorus/pull/270))
- rename method from 'Clone' to 'clone' in 'Engine' class to match the java naming convention and definiont in the of java.lang.Object. ([#268](https://github.com/microsoft/regorus/pull/268))
- Suppress clippy unused warning ([#269](https://github.com/microsoft/regorus/pull/269))
- Provide ability to get JSON representation of policy AST ([#266](https://github.com/microsoft/regorus/pull/266))
- Update OPA tests to v0.65.0 ([#264](https://github.com/microsoft/regorus/pull/264))
- Allow lexer to be used for other policy languages ([#262](https://github.com/microsoft/regorus/pull/262))

## [0.2.0](https://github.com/microsoft/regorus/compare/regorus-v0.1.5...regorus-v0.2.0) - 2024-05-30

### Other
- Add release-plz config to publish only regorus package ([#259](https://github.com/microsoft/regorus/pull/259))
- Revert "chore: release v0.2.0 ([#257](https://github.com/microsoft/regorus/pull/257))" ([#258](https://github.com/microsoft/regorus/pull/258))
- release v0.2.0 ([#257](https://github.com/microsoft/regorus/pull/257))
- Fix release-plz hash ([#256](https://github.com/microsoft/regorus/pull/256))
- non collections should evaluate to false ([#253](https://github.com/microsoft/regorus/pull/253))
- Fix merge issue ([#252](https://github.com/microsoft/regorus/pull/252))
- Update bindings to include newer APIs ([#250](https://github.com/microsoft/regorus/pull/250))
- update ruby bindings version to 0.1.5, bump deps ([#251](https://github.com/microsoft/regorus/pull/251))
- Use correct docsrs feature annotation ([#248](https://github.com/microsoft/regorus/pull/248))
- Lockdown kata test prints as well as prints of various values ([#249](https://github.com/microsoft/regorus/pull/249))
- Fix bindings and add CI tests ([#247](https://github.com/microsoft/regorus/pull/247))
- Add test-ruby CI for github actions ([#244](https://github.com/microsoft/regorus/pull/244))
- Update `README.md` for Java bindings to mention we don't publish to ([#246](https://github.com/microsoft/regorus/pull/246))
- Update itertools requirement from 0.12.1 to 0.13.0 ([#245](https://github.com/microsoft/regorus/pull/245))
- Update ruby bindings for add_policy and add_policy_from_file to return package name ([#240](https://github.com/microsoft/regorus/pull/240))
- Provide a way to obtain package names of loaded policies ([#239](https://github.com/microsoft/regorus/pull/239))
- `c_no_std` binding to show use in C freestanding environments. ([#238](https://github.com/microsoft/regorus/pull/238))
- Bump rexml in /bindings/ruby in the bundler group across 1 directory ([#236](https://github.com/microsoft/regorus/pull/236))
- Update prettydiff requirement from 0.6.4 to 0.7.0 ([#234](https://github.com/microsoft/regorus/pull/234))
- Update jsonschema requirement from 0.17.1 to 0.18.0 ([#235](https://github.com/microsoft/regorus/pull/235))
- no_std support ([#232](https://github.com/microsoft/regorus/pull/232))
- add `std` feature ([#231](https://github.com/microsoft/regorus/pull/231))
- Tests from MSFT fork of kata-containers ([#230](https://github.com/microsoft/regorus/pull/230))
- Use alloc, core instead of std ([#225](https://github.com/microsoft/regorus/pull/225))

## [0.1.5](https://github.com/microsoft/regorus/compare/regorus-v0.1.4...regorus-v0.1.5) - 2024-05-07

### Added
- Support policy files greater than 64KB in size ([#217](https://github.com/microsoft/regorus/pull/217))
- Add tests for kata containers policies ([#221](https://github.com/microsoft/regorus/pull/221))
- Support for OPA v0.64.0 ([#219](https://github.com/microsoft/regorus/pull/219))
  - New builtin `json.marshal_with_options`
### Changed
- Improve example in readme ([#224](https://github.com/microsoft/regorus/pull/224))
### Fixed
- OPA Conformance: Do not interpret # within regular string ([#216](https://github.com/microsoft/regorus/pull/216))

## [0.1.4](https://github.com/microsoft/regorus/compare/regorus-v0.1.3...regorus-v0.1.4) - 2024-04-22

### Other
- early return ([#189](https://github.com/microsoft/regorus/pull/189))
- Fix anyhow dependency issues ([#208](https://github.com/microsoft/regorus/pull/208))
- remove unused compact-rc dependency ([#207](https://github.com/microsoft/regorus/pull/207))

## [0.1.3](https://github.com/microsoft/regorus/compare/regorus-v0.1.2...regorus-v0.1.3) - 2024-04-11

### Other
- Add a note in example to prefer eval_rule over eval_query ([#204](https://github.com/microsoft/regorus/pull/204))
- Do not enable serde_json/arbitrary_precision by default ([#203](https://github.com/microsoft/regorus/pull/203))
- Rewrite so that code compiles with chrono_tz 0.8.5 and 0.9.0 ([#201](https://github.com/microsoft/regorus/pull/201))
- update ruby bindings ([#200](https://github.com/microsoft/regorus/pull/200))
- Store Value instances in AST for strings, numbers and idents ([#197](https://github.com/microsoft/regorus/pull/197))
- :Value> and From<serde_yaml::Value> ([#196](https://github.com/microsoft/regorus/pull/196))
- Build dependency on git only if opa.runtime feature is enabled. ([#194](https://github.com/microsoft/regorus/pull/194))
- Update to opa v0.63.0 ([#192](https://github.com/microsoft/regorus/pull/192))
- Update pyo3 requirement from 0.20.2 to 0.21.0 ([#190](https://github.com/microsoft/regorus/pull/190))
- Ruby bindings for existing FFI methods, plus eval_rule() ([#188](https://github.com/microsoft/regorus/pull/188))
- Evaluate rules directly instead of queries ([#186](https://github.com/microsoft/regorus/pull/186))
- Remove cruft. ([#184](https://github.com/microsoft/regorus/pull/184))

## [0.1.2](https://github.com/microsoft/regorus/compare/regorus-v0.1.1...regorus-v0.1.2) - 2024-03-22

### Other
- Handle non simple refs in chained expressions ([#182](https://github.com/microsoft/regorus/pull/182))
- Ability to gather print statements ([#179](https://github.com/microsoft/regorus/pull/179))
- Top-down evaluation ([#177](https://github.com/microsoft/regorus/pull/177))
- Make unary `-` operator OPA compatible. ([#175](https://github.com/microsoft/regorus/pull/175))
- Don't use deprecated chrono `Duration` methods ([#173](https://github.com/microsoft/regorus/pull/173))
- Propagate Undefined in object expressions ([#171](https://github.com/microsoft/regorus/pull/171))
- Bump to OPA v0.62.0 ([#169](https://github.com/microsoft/regorus/pull/169))
- Fix regression ([#164](https://github.com/microsoft/regorus/pull/164))
- Separately keep track of whether rules have been evaluated or not ([#163](https://github.com/microsoft/regorus/pull/163))
- Link Linux libraries against glibc 2.17 using `cargo-zigbuild` ([#158](https://github.com/microsoft/regorus/pull/158))

## [0.1.1](https://github.com/microsoft/regorus/compare/regorus-v0.1.0...regorus-v0.1.1) - 2024-02-23

### Other
- Handle else block without body ([#155](https://github.com/microsoft/regorus/pull/155))
- Ignore errors from builtin functions in non strict mode ([#154](https://github.com/microsoft/regorus/pull/154))
- Java publishing ([#151](https://github.com/microsoft/regorus/pull/151))
- Document coverage feature; Convenience query functions ([#152](https://github.com/microsoft/regorus/pull/152))
- Policy Coverage ([#149](https://github.com/microsoft/regorus/pull/149))
- Initial implementation of policy coverage ([#146](https://github.com/microsoft/regorus/pull/146))
- Java bindings ([#147](https://github.com/microsoft/regorus/pull/147))
- Preserve false in single-expression queries ([#145](https://github.com/microsoft/regorus/pull/145))
- Create rust-clippy.yml ([#143](https://github.com/microsoft/regorus/pull/143))
- `arc` feature to enable using Engine and other data structures from multiple threads ([#142](https://github.com/microsoft/regorus/pull/142))
- genpolicy tweaks ([#141](https://github.com/microsoft/regorus/pull/141))
- io.jwt.decode ([#140](https://github.com/microsoft/regorus/pull/140))
- Use compact_rc ([#139](https://github.com/microsoft/regorus/pull/139))
- Scripting tweaks ([#138](https://github.com/microsoft/regorus/pull/138))

## [0.1.0-alpha.3](https://github.com/microsoft/regorus/compare/regorus-v0.1.0-alpha.2...regorus-v0.1.0-alpha.3) - 2024-02-01

### Fixed
- fix bitwise.and and add tests ([#19](https://github.com/microsoft/regorus/pull/19))

### Other
- Document bindings ([#119](https://github.com/microsoft/regorus/pull/119))
- Conform to OPA 0.61.0. ([#118](https://github.com/microsoft/regorus/pull/118))
- Update publish-python.yml
- Publish python packages ([#117](https://github.com/microsoft/regorus/pull/117))
- Publish wasm ([#116](https://github.com/microsoft/regorus/pull/116))
- Set working-directory for wasm-pack
- Python bindings ([#115](https://github.com/microsoft/regorus/pull/115))
- WASM binding ([#114](https://github.com/microsoft/regorus/pull/114))
- release ([#112](https://github.com/microsoft/regorus/pull/112))
- Improve crate documentation ([#111](https://github.com/microsoft/regorus/pull/111))
- Try out manual trigger for release-plz ([#110](https://github.com/microsoft/regorus/pull/110))
- - Document Location, Expression, QueryResult ([#109](https://github.com/microsoft/regorus/pull/109))
- Update Cargo.toml ([#108](https://github.com/microsoft/regorus/pull/108))
- Change version to `0.1.0-alpha.1` ([#107](https://github.com/microsoft/regorus/pull/107))
- Add crate documentation ([#106](https://github.com/microsoft/regorus/pull/106))
- Release preparation ([#105](https://github.com/microsoft/regorus/pull/105))
- Update READEME.md with current status, grammar etc. ([#102](https://github.com/microsoft/regorus/pull/102))
- Implement builtin `time.parse_duration_ns` method ([#100](https://github.com/microsoft/regorus/pull/100))
- Implement import keyword ([#101](https://github.com/microsoft/regorus/pull/101))
- OPA conformance: Pass refheads test suite ([#90](https://github.com/microsoft/regorus/pull/90))
- OPA conformance: Ensure that `withkeyword` OPA tests pass ([#88](https://github.com/microsoft/regorus/pull/88))
- Handle walk builtin as a loop expression ([#86](https://github.com/microsoft/regorus/pull/86))
- Implement most of the builtin `time` module ([#82](https://github.com/microsoft/regorus/pull/82))
- OPA Conformance
- OPA conformance ([#81](https://github.com/microsoft/regorus/pull/81))
- More OPA conformance ([#77](https://github.com/microsoft/regorus/pull/77))
- OPA conformance ([#71](https://github.com/microsoft/regorus/pull/71))
- Builtin UUID module ([#68](https://github.com/microsoft/regorus/pull/68))
- Add tests for builtin `string::format_int` method ([#65](https://github.com/microsoft/regorus/pull/65))
- More builtins and semantic improvements ([#66](https://github.com/microsoft/regorus/pull/66))
- More OPA conformance; in-progress: ability to trace interpreter ([#63](https://github.com/microsoft/regorus/pull/63))
- More OPA conformant semantics ([#62](https://github.com/microsoft/regorus/pull/62))
- Updated readme. Added bundle support. ([#61](https://github.com/microsoft/regorus/pull/61))
- crypto builtins ([#57](https://github.com/microsoft/regorus/pull/57))
- Regex and Glob builtins ([#56](https://github.com/microsoft/regorus/pull/56))
- Formalize concept of a Number ([#55](https://github.com/microsoft/regorus/pull/55))
- Lock down ACI tests and more OPA test folders ([#54](https://github.com/microsoft/regorus/pull/54))
- Fix scheduling regression ([#53](https://github.com/microsoft/regorus/pull/53))
- add full api to engine ([#50](https://github.com/microsoft/regorus/pull/50))
- Use Rc<str> instead of string. ([#52](https://github.com/microsoft/regorus/pull/52))
- More library functions ([#51](https://github.com/microsoft/regorus/pull/51))
- Added semver.is_valid and semver.compare ([#49](https://github.com/microsoft/regorus/pull/49))
- OPA conformance tests ([#45](https://github.com/microsoft/regorus/pull/45))
- Avoid dependency on `source lifetime. ([#43](https://github.com/microsoft/regorus/pull/43))
- Allow with modifier for builtin and user functions ([#42](https://github.com/microsoft/regorus/pull/42))
- Special cases of refs to data ([#41](https://github.com/microsoft/regorus/pull/41))
- Fix scheduling statements that don't create bindings ([#40](https://github.com/microsoft/regorus/pull/40))
- Ability to run the OPA testsuite ([#39](https://github.com/microsoft/regorus/pull/39))
- Engine ([#38](https://github.com/microsoft/regorus/pull/38))
- Use Ref for storing ast nodes in collections. ([#37](https://github.com/microsoft/regorus/pull/37))
- all, any deprecated functions ([#35](https://github.com/microsoft/regorus/pull/35))
- all, any deprecated functions ([#34](https://github.com/microsoft/regorus/pull/34))
- Improvements ([#33](https://github.com/microsoft/regorus/pull/33))
- Order query expression results ([#32](https://github.com/microsoft/regorus/pull/32))
- Scheduling of statements in user queries ([#31](https://github.com/microsoft/regorus/pull/31))
- eval, lex, parse commands ([#30](https://github.com/microsoft/regorus/pull/30))
- eval_user_query for OPA style results ([#29](https://github.com/microsoft/regorus/pull/29))
- Arity for builtins ([#28](https://github.com/microsoft/regorus/pull/28))
- Handle chained _ ([#27](https://github.com/microsoft/regorus/pull/27))
- Minimize PR 22  ([#26](https://github.com/microsoft/regorus/pull/26))
- improve errors location ([#23](https://github.com/microsoft/regorus/pull/23))
- Fix clippy warning ([#25](https://github.com/microsoft/regorus/pull/25))
- negation of an undefined value should return true ([#21](https://github.com/microsoft/regorus/pull/21))
- Ensure that scopes are cleaned up correctly upon error. ([#20](https://github.com/microsoft/regorus/pull/20))
- support of or-functions ([#18](https://github.com/microsoft/regorus/pull/18))
- Statement Scheduler Implementation
- Remove unnecessary lifetime
- json.filter, object.filter, object.get, object.keys, object.remove
- :to_number builtin
- :trace builtin
- bitwise builtins
- :print builtin
- Partial sprintf implementation.
- All string functions except sprintf. TODO: Add tests
- More string functions without tests
- More string functions
- concat and contains
- string concat (WIP)
- Support build on non Linux platforms
- Prepare for upstreaming
- Test for multi-assign
- Support dependencies between vars defined in same statement
- Statement scheduler (WIP)
- Print small-form table of files without 100% coverage.
- Code tweaks to improve coverage
- Tests for aggregates builtins
- Tests for numbers builtins
- Tests for arrays builtins
- Tests for types functions
- Destructuring of arrays and objects in some-in expressions
- `some .. in` implementation
- Fix key, value in membership and some-in
- refactor
- Arrays and Aggregates
- Implement `every` statement ([#4](https://github.com/microsoft/regorus/pull/4))
- Set loop index variable if not "_" ([#3](https://github.com/microsoft/regorus/pull/3))
- Allow comprehensions in default value. ([#2](https://github.com/microsoft/regorus/pull/2))
- Lock down numbers
- mod function
- Builtin functions for numbers (WIP)
- Implement comparison operators. Formalize semantics.
- Rework assign operations ([#6](https://github.com/microsoft/regorus/pull/6))
- Locked down supported values in default rule.
- Improvements to github workflow ([#4](https://github.com/microsoft/regorus/pull/4))
- Update name to regorus
- Update rust.yml
- Add simple git action
- Add missing config.toml
- Update license to MIT
- Code from github.com/anakrish/rego-rs
- SUPPORT.md committed
- SECURITY.md committed
- README.md committed
- LICENSE committed
- CODE_OF_CONDUCT.md committed
- Initial commit

## [0.1.0-alpha.2](https://github.com/microsoft/regorus/compare/v0.1.0-alpha.1...v0.1.0-alpha.2) - 2024-01-19

### Other
- Improve crate documentation ([#111](https://github.com/microsoft/regorus/pull/111))
- Try out manual trigger for release-plz ([#110](https://github.com/microsoft/regorus/pull/110))
- - Document Location, Expression, QueryResult ([#109](https://github.com/microsoft/regorus/pull/109))

## [0.1.0-alpha.1](https://github.com/microsoft/regorus/releases/tag/v0.1.0-alpha.1) - 2024-01-15

### Fixed
- fix bitwise.and and add tests ([#19](https://github.com/microsoft/regorus/pull/19))

### Other
- Change version to `0.1.0-alpha.1`
- Add crate documentation ([#106](https://github.com/microsoft/regorus/pull/106))
- Release preparation ([#105](https://github.com/microsoft/regorus/pull/105))
- Update READEME.md with current status, grammar etc. ([#102](https://github.com/microsoft/regorus/pull/102))
- Implement builtin `time.parse_duration_ns` method ([#100](https://github.com/microsoft/regorus/pull/100))
- Implement import keyword ([#101](https://github.com/microsoft/regorus/pull/101))
- OPA conformance: Pass refheads test suite ([#90](https://github.com/microsoft/regorus/pull/90))
- OPA conformance: Ensure that `withkeyword` OPA tests pass ([#88](https://github.com/microsoft/regorus/pull/88))
- Handle walk builtin as a loop expression ([#86](https://github.com/microsoft/regorus/pull/86))
- Implement most of the builtin `time` module ([#82](https://github.com/microsoft/regorus/pull/82))
- OPA Conformance
- OPA conformance ([#81](https://github.com/microsoft/regorus/pull/81))
- More OPA conformance ([#77](https://github.com/microsoft/regorus/pull/77))
- OPA conformance ([#71](https://github.com/microsoft/regorus/pull/71))
- Builtin UUID module ([#68](https://github.com/microsoft/regorus/pull/68))
- Add tests for builtin `string::format_int` method ([#65](https://github.com/microsoft/regorus/pull/65))
- More builtins and semantic improvements ([#66](https://github.com/microsoft/regorus/pull/66))
- More OPA conformance; in-progress: ability to trace interpreter ([#63](https://github.com/microsoft/regorus/pull/63))
- More OPA conformant semantics ([#62](https://github.com/microsoft/regorus/pull/62))
- Updated readme. Added bundle support. ([#61](https://github.com/microsoft/regorus/pull/61))
- crypto builtins ([#57](https://github.com/microsoft/regorus/pull/57))
- Regex and Glob builtins ([#56](https://github.com/microsoft/regorus/pull/56))
- Formalize concept of a Number ([#55](https://github.com/microsoft/regorus/pull/55))
- Lock down ACI tests and more OPA test folders ([#54](https://github.com/microsoft/regorus/pull/54))
- Fix scheduling regression ([#53](https://github.com/microsoft/regorus/pull/53))
- add full api to engine ([#50](https://github.com/microsoft/regorus/pull/50))
- Use Rc<str> instead of string. ([#52](https://github.com/microsoft/regorus/pull/52))
- More library functions ([#51](https://github.com/microsoft/regorus/pull/51))
- Added semver.is_valid and semver.compare ([#49](https://github.com/microsoft/regorus/pull/49))
- OPA conformance tests ([#45](https://github.com/microsoft/regorus/pull/45))
- Avoid dependency on `source lifetime. ([#43](https://github.com/microsoft/regorus/pull/43))
- Allow with modifier for builtin and user functions ([#42](https://github.com/microsoft/regorus/pull/42))
- Special cases of refs to data ([#41](https://github.com/microsoft/regorus/pull/41))
- Fix scheduling statements that don't create bindings ([#40](https://github.com/microsoft/regorus/pull/40))
- Ability to run the OPA testsuite ([#39](https://github.com/microsoft/regorus/pull/39))
- Engine ([#38](https://github.com/microsoft/regorus/pull/38))
- Use Ref for storing ast nodes in collections. ([#37](https://github.com/microsoft/regorus/pull/37))
- all, any deprecated functions ([#35](https://github.com/microsoft/regorus/pull/35))
- all, any deprecated functions ([#34](https://github.com/microsoft/regorus/pull/34))
- Improvements ([#33](https://github.com/microsoft/regorus/pull/33))
- Order query expression results ([#32](https://github.com/microsoft/regorus/pull/32))
- Scheduling of statements in user queries ([#31](https://github.com/microsoft/regorus/pull/31))
- eval, lex, parse commands ([#30](https://github.com/microsoft/regorus/pull/30))
- eval_user_query for OPA style results ([#29](https://github.com/microsoft/regorus/pull/29))
- Arity for builtins ([#28](https://github.com/microsoft/regorus/pull/28))
- Handle chained _ ([#27](https://github.com/microsoft/regorus/pull/27))
- Minimize PR 22  ([#26](https://github.com/microsoft/regorus/pull/26))
- improve errors location ([#23](https://github.com/microsoft/regorus/pull/23))
- Fix clippy warning ([#25](https://github.com/microsoft/regorus/pull/25))
- negation of an undefined value should return true ([#21](https://github.com/microsoft/regorus/pull/21))
- Ensure that scopes are cleaned up correctly upon error. ([#20](https://github.com/microsoft/regorus/pull/20))
- support of or-functions ([#18](https://github.com/microsoft/regorus/pull/18))
- Statement Scheduler Implementation
- Remove unnecessary lifetime
- json.filter, object.filter, object.get, object.keys, object.remove
- :to_number builtin
- :trace builtin
- bitwise builtins
- :print builtin
- Partial sprintf implementation.
- All string functions except sprintf. TODO: Add tests
- More string functions without tests
- More string functions
- concat and contains
- string concat (WIP)
- Support build on non Linux platforms
- Prepare for upstreaming
- Test for multi-assign
- Support dependencies between vars defined in same statement
- Statement scheduler (WIP)
- Print small-form table of files without 100% coverage.
- Code tweaks to improve coverage
- Tests for aggregates builtins
- Tests for numbers builtins
- Tests for arrays builtins
- Tests for types functions
- Destructuring of arrays and objects in some-in expressions
- `some .. in` implementation
- Fix key, value in membership and some-in
- refactor
- Arrays and Aggregates
- Implement `every` statement ([#4](https://github.com/microsoft/regorus/pull/4))
- Set loop index variable if not "_" ([#3](https://github.com/microsoft/regorus/pull/3))
- Allow comprehensions in default value. ([#2](https://github.com/microsoft/regorus/pull/2))
- Lock down numbers
- mod function
- Builtin functions for numbers (WIP)
- Implement comparison operators. Formalize semantics.
- Rework assign operations ([#6](https://github.com/microsoft/regorus/pull/6))
- Locked down supported values in default rule.
- Improvements to github workflow ([#4](https://github.com/microsoft/regorus/pull/4))
- Update name to regorus
- Update rust.yml
- Add simple git action
- Add missing config.toml
- Update license to MIT
- Code from github.com/anakrish/rego-rs
- SUPPORT.md committed
- SECURITY.md committed
- README.md committed
- LICENSE committed
- CODE_OF_CONDUCT.md committed
- Initial commit
