From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.
From Huma Require Import HumaDutWbRobEdge HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutWbRobEnqueue HumaDutWbRobGeneration HumaDutWbRobOrdinary
 HumaDutRobDoneRetention HumaDutRobDoneHistory.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutWbRobExecution HumaDutWbRobTransition HumaDutWbRobNonzero
 HumaDutWbRobCommit.

From Huma Require Import HumaDutCsrPathClassHistory.

From Huma Require Import HumaDutRobDoneRetention.
From Huma Require Import HumaDutCsrPathClassHistory.

From Huma Require Import HumaDutWbRobExpected HumaDutWbRobCapture.
Module CsrPathCompletion.
Import WbRobNonzero WbRobRetained WbRobTransition.
Lemma seed init env s k n t m :
 DutTrace.legal init env s k -> WbRobGeneration.origin env s k n t m ->
 allocated_lane s k n t m /\
 RobIndex.phy_pending (fst(s(S(S t)))) n=WbRobExecution.mask s t m.
Proof.
 intros L O. destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (T&N&_).
 destruct O as [[_ [C U]] I].
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as E.
 destruct (Frame.at_edge _ _ _ _ E) as [d H].
 destruct (WbRobEnqueue.selected _ _ _ _ H N I) as [F D].
 split;[exact (conj (conj T (conj F U)) I)|].
 pose proof (WbRobCommit.running _ _ _ _ E (proj1 (C (S t) ltac:(lia)))) as R.
 pose proof (WbRobCapture.outcome _ _ _ _ _ _ (prefix _ _ _ _ _ L T)
   (WbRobEdge.physical _ N)) as Q.
 cbv zeta in Q. unfold WbRobEdge.replaced in F.
 rewrite R,F,(WbRobExpected.mux _ _ _ H N),D in Q. exact Q.
Qed.
Definition delivery (s:nat->IFF) k n t :=
 exists j, (S(S t)<=j<k)%nat /\ clears s j n /\ causes (fst(s j)) n /\
   (forall u,(S(S t)<=u<k)%nat -> clears s u n -> u=j).
(* This proof works even for CSR instructions writing rd=x0. The
   destination tag is never used to establish allocation or readiness. *)
Lemma once init env s k i t m :
 DutTrace.legal init env s (S k) ->
 let old:=fst(s k) in let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.taken old=false ->
 WbRobGeneration.origin env s k n t m -> WbRobExecution.expects s t m ->
 delivery s k n t.
Proof.
 intros L old n E N O W. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (T&J&_).
 destruct (seed _ _ _ _ _ _ _ P O) as [A S0].
 destruct O as [[_ [C U]] I].
 refine (WbRobTransition.once _ _ _ _ _ _ P J T U _ _ _).
 - intros q B. exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ q P ltac:(lia))
    (proj1 (C q ltac:(lia)))).
 - unfold waiting. rewrite S0. exact W.
 - exact (proj1 (proj2 (RobRetention.event _ _ _ _ _ L E i (Nat.le_refl _)) N)).
Qed.
Theorem csr init env s k i :
 DutTrace.legal init env s (S k) -> RobHistory.redirects env s k ->
 let old:=fst(s k) in let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.taken old=false ->
 RobFlags.kind old i=7 -> exists t m, WbRobGeneration.origin env s k n t m /\ delivery s k n t.
Proof.
 intros L D old n E N K. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (WbRobGeneration.source _ _ _ _ _ P
    (RobHistory.event_source _ _ _ _ _ L E D i (Nat.le_refl i))) as (t&m&O).
 exists t,m. split;[exact O|]. apply (once _ _ _ _ _ _ _ L E N O).
 pose proof (proj1 (seed _ _ _ _ _ _ _ P O)) as A.
 exact (WbRobOrdinary.mask _ _ _ _ _ _ _ P A (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K) _ _ A)).
Qed.
Lemma port d st :
 observed d st -> flag st 57471=true -> flag st 52753=false -> flag st 56672=false ->
 flag st 52768=true.
Proof.
 intros H G A M. pose proof (tap_bit d st H 53196 343 2 ltac:(vm_compute;auto)) as X.
 pose proof (tap_bit d st H 57470 0 288 ltac:(vm_compute;auto)) as Y.
 rewrite (ReadRoute.bit_value _ _ _ _ (gate_and _ _ H 57471 346 42 53196 57470 _ _
   ltac:(vm_compute;reflexivity) X Y)) in G. apply andb_true_iff in G as [V _].
 destruct (flag st 52768) eqn:C;[reflexivity|].
 assert (B:PhysicalGuard.read d st 53196 false).
 { pose proof (tap_bit _ _ H 52753 296 93 ltac:(vm_compute;auto)) as U. rewrite A in U.
   pose proof (tap_bit _ _ H 56672 339 143 ltac:(vm_compute;auto)) as W. rewrite M in W.
   pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as Z. rewrite C in Z.
   apply (Frame.compute _ _ H 53196 1 343 2
      (VExprUniOp VUniOr (join 3 2 (node 52768) (join 2 1 (node 52753) (node 56672)))) 0
      ltac:(vm_compute;reflexivity)).
   unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in U,W,Z.
   rewrite U,W,Z. reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ B) in V. discriminate.
Qed.
End CsrPathCompletion.
