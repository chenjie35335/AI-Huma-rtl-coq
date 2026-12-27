From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutNpcDeepIqLayout.

From Huma Require Import HumaDutStqFastTypeQBDReady.
From Huma Require Import HumaDutStqFastTypeQBDSelect HumaDutStqFastTypeQBDOneHot HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdTree.
From Huma Require Import HumaDutStqFastTypeQBDRead HumaDutStqFastTypeQBDMask HumaDutStqFastTypeQBDFf HumaDutStqFastTypeQBDRow HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdEdge HumaDutGprPermitPins HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero MatchTree MatchExtract MatchFtqBus StqFastTypeQBDReady.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus HumaDutTrapLogic HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutWbBase HumaDutPipelineLoadBusyPins HumaDutStqFastTypeQBWakeSelect.
Import Bus PipelineLoadBusyPins.
From Huma Require Import HumaDutStore HumaDutPack HumaDutPipelineLoadBusyEdge HumaDutCapture.
Import PipelineLoadBusyEdge NativeStore.
From Huma Require Import HumaDutPipelineLoadBusyBus HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBDTag HumaDutStqFastTypeQBDUnique HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdBus HumaDutStqFastTypeQBStdNormal HumaDutStqDataIssue HumaDutWbRobRetained HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBWakeHistory HumaDutStqFastTypeQBDExclusive HumaDutStqFastTypeQBStdWrite HumaDutSelect.
From Huma Require Import HumaDutPipelineLoadBusyMask.
From Huma Require Import HumaDutStqFastTypeQBWakePort.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqOneHot.
Module PipelineLoadBusyPort.
Import PipelineLoadBusyBus PipelineLoadBusyMask.
Definition src l:=nth l [(L 224135 650 963);(L 224169 650 964);(L 224204 650 965);(L 224238 650 966);(L 224271 650 967);(L 224303 650 968)] z.
Definition test l:=nth l [(L 22803 678 13);(L 22815 683 4);(L 22828 688 7);(L 22842 693 9);(L 22855 698 11);(L 22868 704 2)] z.
Definition mark l:=nth l [(L 22804 678 14);(L 22817 683 5);(L 22829 688 8);(L 22843 693 10);(L 22856 698 12);(L 22869 704 3)] z.
Definition inv l:=nth l [(L 22805 743 897);(L 22818 743 900);(L 22830 743 967);(L 22844 743 970);(L 22857 743 973);(L 22870 743 976)] z.
Definition slice l i n:=tap_expr n (ReadZero.t (src l) 168 i).
Lemma pins l : (l<6)%nat ->
 atwidth (src l) 168 /\
 drives (test l) 1 (la (slice l 128 1) (slice l 125 1)) /\
 drives (mark l) 1 (access (slice l 154 7)) /\
 drives (inv l) 1 (VExprUniOp VUniNot (op (mark l))) /\
 drives (request l) 1 (la (op (test l)) (op (inv l))).
Proof. do 6 (destruct l;[intro;vm_compute;repeat split|]);lia. Qed.
Lemma ask d st l : observed d st -> (l<6)%nat -> flag st (id (request l))=false ->
 let z:=word st (id (src l)) in
 Z.testbit z 128=true -> Z.testbit z 125=false \/ awakened st (StqWrite.cut z 154 7)=true.
Proof.
 intros H L0 N z. destruct (pins _ L0) as (A&B&C&D&E).
 assert (G:forall i n,0<=i -> 0<n -> i+n<=168 ->
   Select.good d st n (slice l i n) (StqWrite.cut z i n)).
 { intros i n I W Q. apply (good_tap _ _ H n (ReadZero.t (src l) 168 i) W).
   split;[exact A|]. change (0<=i /\ i+n<=168 /\ 168<2^32);lia. }
 assert (R:forall i,0<=i<168 -> ev d st (slice l i 1)=value 1 (Z.b2z (Z.testbit z i))).
 { intros i I. destruct (G i 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [X Y].
   rewrite Y,<-Reclaim.extract by lia. unfold StqWrite.cut in X |- *.
   destruct (ReadZero.bool1 _ X) as [b V]. rewrite V. destruct b;reflexivity. }
 pose proof (ReadZero.logical _ _ H _ _ _ _ _ B (R 128 ltac:(lia)) (R 125 ltac:(lia))) as Z0.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ (width_of _ _ _ C))) as V.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ E Z0 V) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ U),(StqFastTypeQBWakePort.read _ _ _ _ _ H C (G 154 7 ltac:(lia) ltac:(lia) ltac:(lia))) in N.
 intro T. rewrite T,andb_true_l,andb_false_iff,negb_false_iff in N. exact N.
Qed.
End PipelineLoadBusyPort.

