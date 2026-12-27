import chisel3.stage.ChiselStage
import rvspeccore.checker.CheckerWithAction
import rvspeccore.core.RVConfig

object EmitHuma extends App {
  implicit val cfg: RVConfig = RVConfig(
    "XLEN" -> 32,
    "extensions" -> Seq("I", "M", "Zicsr", "Zifencei", "U", "S"),
    "functions" -> Seq("Privileged", "Interrupts", "TLB", "Svade"),
    "formal" -> Seq("CheckMem", "CheckNPC", "CheckCSRs", "CheckFences", "CheckFetch")
  )
  (new ChiselStage).emitSystemVerilog(
    new CheckerWithAction(enableReg = false),
    Array("--target-dir", "generated")
  )
}
