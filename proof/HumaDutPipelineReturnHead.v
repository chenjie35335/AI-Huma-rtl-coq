From Coq Require Import List ZArith Bool Lia PrimString.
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

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutUChain.
Import Upper.
From Huma Require Import HumaDutUData HumaDutSeqDecode HumaDutStatusBits.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
From Huma Require Import HumaDutUMux.
From Huma Require Import HumaDutNpcNextIndirect HumaDutUValue.
From Huma Require Import HumaDutBankRef HumaDutCsrNormalImmediate HumaDutStqWrite HumaDutCsrWrite.
Import NpcNextIndirect.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathTable HumaDutCsrNormalSkip HumaDutIrqPack HumaDutIrqBits HumaDutTrapLogic.

From Huma Require Import HumaDutRobDoneGrant HumaDutRobDoneLanes HumaDutRobDone HumaDutFenceNextSlot HumaDutNpcRob HumaDutRobDoneSpan HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrPathRoute.
From Huma Require Import HumaDutWbRobMask.
From Huma Require Import HumaDutCsrPathHead HumaDutModeNextFlush.
Module PipelineReturnHead.
Import Result RobFlags RobPermit CsrPathHead.
Definition gate i n:=nth n (gates (line i)) (P 0 0 0,P 0 0 0).
Definition shape f i:=
 wired f (snd (gate i 1)) (test (tap_expr 5 (row i 0)) (RV.lit 5 14)) /\
 wired f (snd (gate i 2)) (test (tap_expr 5 (row i 0)) (RV.lit 5 15)).
Lemma table:let f:=WbRobMask.cache pages in
 shape f 0 /\ shape f 1 /\ shape f 2 /\ shape f 3 /\ shape f 4 /\ shape f 5 /\ shape f 6 /\ shape f 7.
Proof. vm_compute;repeat constructor. Qed.
Lemma mark d st i:observed d st -> (i<8)%nat -> kind st i=14 \/ kind st i=15 ->
 flag st (flush (names i))=true.
Proof.
 intros H I K.
 assert (S0:shape (WbRobMask.cache pages) i).
 { destruct table as (A&B&C&D&E&F&G&J). do 8 (destruct i;[assumption|]);lia. }
 destruct S0 as [U V]. unfold wired in U,V. rewrite WbRobMask.cache_ok in U,V.
 assert (P0:proper 5 (row i 0)) by (do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia).
 pose proof (FenceSlot.kind_eq d st H i _ _ _ 14 P0 U ltac:(lia)) as M.
 pose proof (FenceSlot.kind_eq d st H i _ _ _ 15 P0 V ltac:(lia)) as S0.
 pose proof (restore _ _ _ _ (proj2 (member i ltac:(lia)))) as G.
 assert (G0:path i (id (first (line i))) ((fst (gate i 0),snd (gate i 0))::(fst (gate i 1),snd (gate i 1))::(fst (gate i 2),snd (gate i 2))::skipn 3 (gates (line i))) (last (line i))) by (do 8 (destruct i;[exact G|]);lia).
 destruct G0 as (_&AA&_&BB&_&CC&DD).
 assert (Z:PhysicalGuard.read d st (id (fst (gate i 0))) (flag st (id (fst (gate i 0))))).
 { apply (tap_bit _ _ H _ (pg (fst (gate i 0))) (ix (fst (gate i 0)))).
   do 8 (destruct i;[vm_compute;auto|]);lia. }
 pose proof (gate_or _ _ H _ _ _ _ _ _ _ BB Z M) as Y.
 pose proof (gate_or _ _ H _ _ _ _ _ _ _ CC Y S0) as X.
 assert (B:PhysicalGuard.read d st (id (last (line i))) true).
 { refine (propagate _ _ H _ _ _ I _ DD _). destruct K as [K|K];rewrite K,!orb_true_r in X;exact X. }
 apply (ReadRoute.bit_value d st). do 8 (destruct i;[exact B|]);lia.
Qed.
Theorem event start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let old:=fst (s j) in Priority.event (env j) (env (S j)) old i ->
 (kind old i=14 \/ kind old i=15) -> i=O /\ flag old 89879=true /\ RobSpan.count old=1%nat.
Proof.
 intros L I old E K.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (RobDone.event _ _ _ _ _ L E) as [_ [_ [A [_ [P F]]]]]. fold old in A,P,F.
 assert (V:RobDone.single old=true).
 { destruct (RobDone.single old) eqn:S;[reflexivity|].
   pose proof (proj2 (proj1 (proj1 (proj2 (P eq_refl) i (Nat.le_refl i))))) as M.
   rewrite (mark d old i H I K) in M. discriminate. }
 assert (X:i=O).
 { unfold RobDone.single in V. apply orb_true_iff in V as [T|T];[exact (A T)|exact (proj1 (F T))]. }
 subst i. pose proof (ModeNextFlush.flush d old H O (proj2 (proj2 E)) K) as G. split;[reflexivity|]. split;[exact G|].
 fold old in H. unfold RobSpan.count. unfold flag in G. apply Z.eqb_eq in G.
 rewrite (NpcRob.flush_mask _ _ H ltac:(lia)). reflexivity.
Qed.
End PipelineReturnHead.
