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
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus HumaDutTrapLogic HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutWbBase HumaDutPipelineBruBusyPins HumaDutStqFastTypeQBWakeSelect.
Import Bus PipelineBruBusyPins.
From Huma Require Import HumaDutStore HumaDutPack HumaDutPipelineBruBusyEdge HumaDutCapture.
Import PipelineBruBusyEdge NativeStore.
From Huma Require Import HumaDutPipelineBruBusyBus HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBDTag HumaDutStqFastTypeQBDUnique HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdBus HumaDutStqFastTypeQBStdNormal HumaDutStqDataIssue HumaDutWbRobRetained HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBWakeHistory HumaDutStqFastTypeQBDExclusive HumaDutStqFastTypeQBStdWrite HumaDutSelect.
From Huma Require Import HumaDutPipelineBruBusyMask.
From Huma Require Import HumaDutStqFastTypeQBWakePort.
From Huma Require Import HumaDutNpcDeepIqLayout HumaDutNpcDeepIqStage.
Module PipelineBruBusyPort.

Import PipelineBruBusyBus PipelineBruBusyMask.
Definition src (side:bool) l:=nth l (if side then [(L 224661 650 977);(L 224696 650 978);(L 224730 650 979);(L 224765 650 980);(L 224799 650 981)] else [(L 224661 650 977);(L 224696 650 978);(L 224730 650 979);(L 224765 650 980);(L 224799 650 981)]) z.
Definition test (side:bool) l:=nth l (if side then [(L 32720 729 15);(L 32732 732 9);(L 32745 735 3);(L 32757 737 10);(L 32770 740 4)] else [(L 32715 729 13);(L 32728 732 7);(L 32741 735 1);(L 32753 737 8);(L 32766 740 2)]) z.
Definition mark (side:bool) l:=nth l (if side then [(L 32721 729 16);(L 32733 732 10);(L 32746 735 4);(L 32758 737 11);(L 32771 740 5)] else [(L 32717 729 14);(L 32729 732 8);(L 32742 735 2);(L 32754 737 9);(L 32767 740 3)]) z.
Definition inv (side:bool) l:=nth l (if side then [(L 32722 743 1084);(L 32734 743 1087);(L 32747 743 1122);(L 32759 743 1125);(L 32772 743 1128)] else [(L 32718 743 1083);(L 32730 743 1086);(L 32743 743 1121);(L 32755 743 1124);(L 32768 743 1127)]) z.
Definition slice (side:bool) l i n:=tap_expr n (ReadZero.t (src side l) 168 i).
Lemma pins (side:bool) l : (l<5)%nat ->
 atwidth (src side l) 168 /\
 drives (test side l) 1 (la (slice side l (if side then 127 else 128) 1) (slice side l (if side then 124 else 125) 1)) /\
 drives (mark side l) 1 (access (slice side l (if side then 147 else 154) 7)) /\
 drives (inv side l) 1 (VExprUniOp VUniNot (op (mark side l))) /\
 drives (request side l) 1 (la (op (test side l)) (op (inv side l))).
Proof. destruct side;do 5 (destruct l;[intro;vm_compute;repeat split|]);lia. Qed.
Lemma ask (side:bool) d st l : observed d st -> (l<5)%nat -> flag st (id (request side l))=false ->
 let z:=word st (id (src side l)) in
 Z.testbit z (if side then 127 else 128)=true -> Z.testbit z (if side then 124 else 125)=false \/ awakened st (StqWrite.cut z (if side then 147 else 154) 7)=true.
Proof.
 intros H L0 N z. destruct (pins side _ L0) as (A&B&C&D&E).
 assert (G:forall i n,0<=i -> 0<n -> i+n<=168 ->
   Select.good d st n (slice side l i n) (StqWrite.cut z i n)).
 { intros i n I W Q. apply (good_tap _ _ H n (ReadZero.t (src side l) 168 i) W).
   split;[exact A|]. change (0<=i /\ i+n<=168 /\ 168<2^32);lia. }
 assert (R:forall i,0<=i<168 -> ev d st (slice side l i 1)=value 1 (Z.b2z (Z.testbit z i))).
 { intros i I. destruct (G i 1 ltac:(destruct side;lia) ltac:(destruct side;lia) ltac:(destruct side;lia)) as [X Y].
   rewrite Y,<-Reclaim.extract by lia. unfold StqWrite.cut in X |- *.
   destruct (ReadZero.bool1 _ X) as [b V]. rewrite V. destruct b;reflexivity. }
 pose proof (ReadZero.logical _ _ H _ _ _ _ _ B (R (if side then 127 else 128) ltac:(destruct side;lia)) (R (if side then 124 else 125) ltac:(destruct side;lia))) as Z0.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ (width_of _ _ _ C))) as V.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ E Z0 V) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ U),(StqFastTypeQBWakePort.read _ _ _ _ _ H C (G (if side then 147 else 154) 7 ltac:(destruct side;lia) ltac:(destruct side;lia) ltac:(destruct side;lia))) in N.
 intro T. rewrite T,andb_true_l,andb_false_iff,negb_false_iff in N. exact N.
Qed.

End PipelineBruBusyPort.

