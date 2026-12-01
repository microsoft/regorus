use junco_core::limits::{LimitError, Limits};

pub struct Cap(pub u64);

impl Limits for Cap {
    fn rlimit(&self) -> Option<u64> {
        Some(self.0)
    }
    fn checkpoint(&mut self) -> Result<(), LimitError> {
        Ok(())
    }
    fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
        Ok(())
    }
    fn enforce_memory(&mut self) -> Result<(), LimitError> {
        Ok(())
    }
}
