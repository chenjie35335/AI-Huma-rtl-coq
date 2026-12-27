From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutGprIqStage.
From Huma Require Import HumaDutCsrPathRowLaunch HumaDutCsrPathRowRead.
From Huma Require Import HumaDutCsrPathRowIssue.
From Huma Require Import HumaDutStqFastTypeQBHeldArrival HumaDutStqFastTypeQBHeldDuo
 HumaDutStqFastTypeQBHeldSerial HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutStqFastTypeQBHeldIntMaskPins HumaDutCsrPathRowReady
 HumaDutCsrPathRowFf HumaDutPipelineCell.

From Huma Require Import HumaDutStqFastTypeQBHeldIntFlow HumaDutStqFastTypeQBHeldBefore
 HumaDutNpcDeepMaskBase HumaDutNpcDeepTagMarked HumaDutNpcDeepTagUnited HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBUnited.

From Huma Require Import HumaDutGprIqHistory HumaDutGprIqDispatch HumaDutGprIqRequest HumaDutStqWrite
 HumaDutRobDoneEnqueue HumaDutCsrPathRowHistory HumaDutCsrPathRowDispatch HumaDutStqDataTag
 HumaDutStqFastTypeQBHeldIntSafe HumaDutWbRobNonzero.
Module StqFastTypeQBWakeCsrResident.
Import CsrPathRowReady CsrPathRowHistory WbRobRetained StqFastTypeQBHeldIntFlow StqDataTag.
Definition row (env:nat->State) (s:nat->IFF) k i t m :=
 GprIqHistory.bound s t k i /\ live (fst(s k)) i=true /\
 GprIqDispatch.placed (fst(s(S t))) m i /\ (number (fst(s(S t))) m<7)%nat /\
 StqWrite.flag_of (fst(s(S t))) (GprIqRequest.fire m)=true /\
 RobEnqueue.active (fst(s(S t))) m /\
 (forall q,(S t<=q<k)%nat -> running env s q).
Lemma origin init env s k i :
 DutTrace.legal init env s k -> (0<k)%nat -> (i<64)%nat -> live (fst(s k)) i=true ->
 exists t m,row env s k i t m.
Proof.
 intros L K I Y.
 destruct (history _ _ _ _ _ L K I Y) as (t&B&F&R).
 pose proof (proj1 B) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [e U].
 destruct (CsrPathRowDispatch.allocation _ _ _ U I F) as (p&P&W&V).
 destruct (StqFastTypeQBHeldArrival.recover _ _ _ U P V) as (m&M&F0&O&G).
 exists t,m. split;[exact B|]. split;[exact Y|]. split.
 - unfold GprIqDispatch.placed. now rewrite <- G.
 - split;[now subst p|auto].
Qed.
Lemma safe init env s k i t m q n :
 DutTrace.legal init env s k -> (n<128)%nat ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 row env s k i t m -> (S(S t)<=q<k)%nat -> WbRobNonzero.allocated_lane s q n t m ->
 NpcDeepLifeWait.survives (fst(s q)) n.
Proof.
 intros L N B P [[T [I Z]] [Y0 [Place [Fit [F [A0 R]]]]]] Q A.
 destruct (NpcDeepTagUnited.maintained _ _ _ _ L B P) as [D [_ Grants]].
 pose proof (StqFastTypeQBHeldIntSafe.undisturbed init env s q k i L (proj2 Q) I ltac:(intros;apply Z;lia) Y0) as J.
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as Lq.
 destruct (Frame.at_edge _ _ _ _ Lq) as [h O].
 destruct (R q ltac:(lia)) as [W [W0 _]].
 pose proof (NpcDeepLifeWait.power _ _ _ _ Lq W) as Reset.
 apply (NpcDeepMaskBase.retain h (fst(s q)) n (pick (fst(s q)) 32 (StqFastTypeQBHeldIntMaskPins.deps i)) O).
 - intros G0 x Z0.
   pose proof (NpcDeepTagMarked.marked init env s q (S t) n m (prefix _ _ _ _ (S q) L ltac:(lia))
     ltac:(intros y Y2;apply D;lia) (Grants q ltac:(lia)) Reset ltac:(lia)
     (proj2 A) (proj2 (proj2 (proj1 A))) G0 x Z0) as Mark.
   pose proof (proj1 (PhysicalPc.get h (fst(s q)) O 236989 5 849 1017 ltac:(vm_compute;auto))) as Bound.
   rewrite (deps _ _ _ O I).
   apply (prior init env s (S t) q m i (word (fst(s q)) 236989) Lq ltac:(lia) I Bound).
   + intros;apply R;lia.
   + intros;apply Z;lia.
   + exact (conj A0 F).
   + exact Fit.
   + exact Place.
   + rewrite Nat.max_r by lia. exact Mark.
 - exact (StqFastTypeQBHeldIntMaskPins.detected _ _ _ O I J W0).
Qed.
End StqFastTypeQBWakeCsrResident.
