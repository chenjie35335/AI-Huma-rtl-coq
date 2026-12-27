From Stdlib Require Import ZArith Lia.
From Huma Require Import HumaWalkChecker.
Local Open Scope Z_scope.
Module PipelineRootSwitch.
(* A DTLB hit saves the VPN.  A different ASID is not sufficient to
   reject a global mapping, but the checker compares even its L1 address. *)
Lemma exact t :
  witness_vpn t / 2^10 = va t / 2^22 ->
  (granted t true = reference_addr t true <-> witness_root t = satp t mod 2^20).
Proof. unfold granted, reference_addr. intros E. rewrite E. lia. Qed.
(* Example for the 7-port DTLB experiment with a supplied walk response.
   This witness does not claim reachability from full processor reset. *)
Definition sample (new : Z) := Build_Translation true 0x40010434 new 0x80000 0x40010 0x20000801.
Example root_switch :
  forall a, a=0x80480001 \/ a=0x80880001 ->
  queried (sample a) true=true /\ returned (sample a) true=true /\
  granted (sample a) true=0x80000400 /\ reference_addr (sample a) true=0x80001400.
Proof. intros a [-> | ->]; vm_compute; repeat split. Qed.
End PipelineRootSwitch.
