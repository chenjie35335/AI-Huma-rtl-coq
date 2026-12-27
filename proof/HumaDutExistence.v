From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutInitial HumaDutInitialSweep HumaDutInitialBoot HumaDutInitialOrder
 HumaDutDivChecks HumaDutDivTotal HumaDutInputState HumaDutEdge HumaDutFrame.
From Huma Require Import HumaDutInitialPass HumaDutEdgeState.
From Huma Require Import HumaDutRun HumaDutEnvironment HumaDutDeterministic HumaDutContinuation.
From Huma Require Import HumaDutAdvance.
Module DutExistence.
Import DutInitial DutRun DutEnvironment.
Lemma transfer : advances.
Proof.
 intros m ins outs rows (M & I & O1 & R & _) start env trace j.
 exact (Advance.advance _ _ _ _ start env trace j M I O1 R).
Qed.
(* One environment produces a single trace, even across arbitrarily
   long prefixes. Uniqueness covers the pending FF updates as well. *)
Theorem legal_iff start env : exists trace,forall k,
 (admissible start env k <-> DutTrace.legal start env trace k) /\
 (forall other,DutTrace.legal start env other k ->
   forall j,(j<=k)%nat -> other j=trace j).
Proof. exact (DutDeterministic.characterization transfer start env). Qed.
Theorem release_reset : exists start env trace,
 (forall k,DutTrace.legal start env trace k) /\
 (forall k,let x:=Z.b2z (negb (Nat.eqb k O)) in
   DutTrace.signal (env k) reset_n_id 1 x /\
   DutTrace.signal (fst (trace k)) PhysicalGuard.running 1 x).
Proof. exact (released transfer). Qed.
Theorem extend start env trace k env' :
 DutTrace.legal start env trace k ->
 (forall j,(j<=k)%nat -> env' j=env j) -> DutContinuation.typed_after env' k ->
 exists trace', (forall j,(j<=k)%nat -> trace' j=trace j) /\
 forall n,DutTrace.legal start env' trace' n.
Proof. exact (DutContinuation.extend transfer start env trace k env'). Qed.
Theorem unbounded start env trace k :
 DutTrace.legal start env trace k ->
 exists env' trace', (forall j,(j<=k)%nat -> env' j=env j /\ trace' j=trace j) /\
 forall n,DutTrace.legal start env' trace' n.
Proof. exact (DutContinuation.unbounded transfer start env trace k). Qed.
Theorem canonical m ins outs rows start env k :
 ready m ins outs rows -> admissible start env k ->
 DutTrace.legal start env (snapshots m ins rows start env) k.
Proof.
 intros R (xs & ys & X & Y & F & S & V). pose proof R as (_ & I & _ & C & _).
 rewrite I in X. rewrite C in Y. injection X as <-. injection Y as <-.
 exact (run _ _ _ _ R _ _ F S k (transfer _ _ _ _ R) V).
Qed.
(* Correctness can be checked on the explicit two-sweep evaluator
   without imposing the checker conclusions as environmental conditions. *)
Theorem assertion_reduction m ins outs rows : ready m ins outs rows ->
 (DutTrace.all_assertions <->
   forall start env k,admissible start env k ->
   DutTrace.safe (fst (snapshots m ins rows start env k))).
Proof.
 intro R. split.
 - intros Safe start env k H. exact (Safe _ _ _ _ (canonical _ _ _ _ _ _ _ R H)).
 - intros Safe start env trace k L.
   pose proof (necessary _ _ _ _ L) as H.
   rewrite (DutDeterministic.same _ _ _ _ _ L (canonical _ _ _ _ _ _ _ R H) k (Nat.le_refl _)).
   exact (Safe _ _ _ H).
Qed.
End DutExistence.
