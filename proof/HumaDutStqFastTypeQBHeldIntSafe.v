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
Module StqFastTypeQBHeldIntSafe.
Import CsrPathRowReady CsrPathRowIssue CsrPathRowLaunch WbRobRetained StqFastTypeQBHeldIntFlow.
Lemma undisturbed init env s a j i:DutTrace.legal init env s j -> (a<j)%nat -> (i<64)%nat ->
 (forall u,(a<=u<j)%nat -> GprIqStage.active (fst(s u)) i=false) ->
 live (fst(s j)) i=true -> flag (fst(s a)) (id (StqFastTypeQBHeldIntMaskPins.accept i))=true.
Proof.
 induction j as [|j IH];intros L A I W V;[lia|].
 destruct (PipelineCell.retained _ _ _ _ _ _ _ _ _ _ _ _ _ L
  (proj1 (GprIqStage.verified _ I)) (CsrPathRowFf.ports _ I) V (W j ltac:(lia))) as [Y [_ X]].
 destruct (Nat.eq_dec a j) as [->|B];[exact X|].
 exact (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) I (fun q B=>W q ltac:(lia)) Y).
Qed.
Theorem safe init env s k n l :
 DutTrace.legal init env s k -> (0<k)%nat -> (n<128)%nat -> (l<6)%nat ->
 flag (fst(s k)) (emit l)=true -> tag (fst(s k)) l=Z.of_nat n ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 StqFastTypeQBHeldBefore.safe s k n l.
Proof.
 intros L K N U E X B P t m q [i [Entry Place]] Q [A _].
 destruct (NpcDeepTagUnited.maintained _ _ _ _ L B P) as [D [_ Grants]].
 destruct (StqFastTypeQBHeldArrival.issued _ _ _ _ _ L K U E) as (a&b&[p [I0 _]]&F&A0&Y&R).
 destruct (StqFastTypeQBHeldDuo.issued _ _ _ _ _ L K U E) as (r&c&Fit&[z [I1 _]]&_&A1&Y1&_).
 pose proof (StqFastTypeQBHeldSerial.same_entry _ _ _ _ _ _ _ _ _ L U I0 Entry) as T0. subst a.
 pose proof (StqFastTypeQBHeldSerial.same_entry _ _ _ _ _ _ _ _ _ L U I1 Entry) as T1. subst r.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 pose proof (WbRobEnqueue.same _ _ n b m H (conj A0 (eq_trans (eq_sym Y) X)) (proj2 A)) as M. subst b.
 pose proof (WbRobEnqueue.same _ _ n c m H (conj A1 (eq_trans (eq_sym Y1) X)) (proj2 A)) as C. subst c.
 destruct Entry as [[T [I Z]] [_ V]].
 destruct (Frame.at_edge _ _ _ _ L) as [e G].
 pose proof (CsrPathRowRead.current _ _ _ _ G U I V) as Y0.
 pose proof (undisturbed init env s q k i L (proj2 Q) I ltac:(intros;apply Z;lia) Y0) as J.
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
End StqFastTypeQBHeldIntSafe.
