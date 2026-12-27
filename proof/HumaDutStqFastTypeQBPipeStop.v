From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBValid.
From Huma Require Import HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBLaneDrop HumaDutStqFastTypeQBFireRoute HumaDutReadRoute HumaDutRobDoneBase.
From Huma Require Import HumaDutStqFastTypeQBPipeDecode HumaDutRobDoneTally HumaDutRobDoneGrant HumaDutRobDoneSend HumaDutCsrIrq HumaDutStqFastTypeQBNoKill HumaDutResetOffers HumaDutResetRename HumaDutStateNextOnce HumaDutRobDoneHead HumaDutNpcNextCache.
From Huma Require Import HumaDutStqFastTypeQBPipeOffer .
Module StqFastTypeQBPipeStop.
Import ExLoadBits RobTally.
Definition stop i:=nth i [(ReadZero.L 223710 451 203);(ReadZero.L 223727 451 204);(ReadZero.L 223745 451 205);(ReadZero.L 223764 451 206);(ReadZero.L 223783 451 207);(ReadZero.L 223802 451 208);(ReadZero.L 223823 451 209);(ReadZero.L 223844 451 210)] (ReadZero.L 0 0 0).
Definition outer i:=nth i [(ReadZero.L 223709 447 437);(ReadZero.L 223726 447 566);(ReadZero.L 223744 447 567);(ReadZero.L 223763 447 568);(ReadZero.L 223782 447 569);(ReadZero.L 223801 447 570);(ReadZero.L 223822 447 571);(ReadZero.L 223843 447 572)] (ReadZero.L 0 0 0).
Definition inner i:=nth i [(ReadZero.L 223708 444 23);(ReadZero.L 223723 444 75);(ReadZero.L 223743 444 76);(ReadZero.L 223762 444 77);(ReadZero.L 223781 444 78);(ReadZero.L 223800 444 79);(ReadZero.L 223820 444 80);(ReadZero.L 223842 444 81)] (ReadZero.L 0 0 0).
Definition no i:=nth i [(ReadZero.L 223707 440 591);(ReadZero.L 223722 440 614);(ReadZero.L 223742 440 615);(ReadZero.L 223761 440 616);(ReadZero.L 223780 440 617);(ReadZero.L 223799 440 618);(ReadZero.L 223819 440 619);(ReadZero.L 223841 440 620)] (ReadZero.L 0 0 0).
Definition ideal i:=nth i [(ReadZero.L 223706 436 949);(ReadZero.L 223721 436 950);(ReadZero.L 223741 436 951);(ReadZero.L 223760 436 952);(ReadZero.L 223779 436 953);(ReadZero.L 223798 436 954);(ReadZero.L 223818 436 955);(ReadZero.L 223840 436 956)] (ReadZero.L 0 0 0).
Definition wa i:=nth i [(ReadZero.L 219858 2 399);(ReadZero.L 219899 2 614);(ReadZero.L 219940 2 835);(ReadZero.L 219981 2 1062);(ReadZero.L 220022 2 1295);(ReadZero.L 220062 3 134);(ReadZero.L 220103 3 379);(ReadZero.L 220144 3 627)] (ReadZero.L 0 0 0).
Definition wb i:=nth i [(ReadZero.L 219897 2 413);(ReadZero.L 219938 2 628);(ReadZero.L 219978 2 849);(ReadZero.L 220019 2 1076);(ReadZero.L 220060 2 1309);(ReadZero.L 220101 3 148);(ReadZero.L 220142 3 393);(ReadZero.L 220182 3 641)] (ReadZero.L 0 0 0).

Definition halt st i:=flag st (id (stop i)).
Definition tree:=Select.tree 1 (op (stop 7)) (op (stop 6)) (op (stop 5)) (op (stop 4)) (op (stop 3)) (op (stop 2)) (op (stop 1)) (op (stop 0)).
Lemma pins i : (i<8)%nat ->
 drives (stop i) 1 (VExprBinOp VBinLAnd (RobTally.raw i) (op (outer i))) /\
 drives (outer i) 1 (VExprBinOp VBinLOr (op (inner i)) (op (wb i))) /\
 drives (inner i) 1 (VExprBinOp VBinLOr (op (no i)) (op (wa i))) /\
 drives (no i) 1 (VExprUniOp VUniNot (op (ideal i))) /\
 located (page (ideal i)) (idx (ideal i)) (id (ideal i)) 1 /\
 located (page (wa i)) (idx (wa i)) (id (wa i)) 1 /\
 located (page (wb i)) (idx (wb i)) (id (wb i)) 1.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Section Gates.
Context {d st} (H:observed d st).
Lemma low u : (u<8)%nat -> take_rename st=true -> PhysicalGuard.read d st (id (stop u)) false.
Proof.
 assert (F:forall i,(i<8)%nat -> Select.good d st 1 (op (stop i)) (Z.b2z (halt st i))).
 { intros i I. split;[destruct (halt _ _);cbn;lia|].
   exact (tap_bit _ _ H (id (stop i)) (page (stop i)) (idx (stop i)) ltac:(unfold located; rewrite (proj1 (pins _ I));split;reflexivity) :
      PhysicalGuard.read d st (id (stop i)) (halt st i)). }

 destruct (Select.packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
   (F 7%nat ltac:(lia)) (F 6%nat ltac:(lia)) (F 5%nat ltac:(lia)) (F 4%nat ltac:(lia))
   (F 3%nat ltac:(lia)) (F 2%nat ltac:(lia)) (F 1%nat ltac:(lia)) (F 0%nat ltac:(lia))) as (_&_&z&E&T).
 intros I I0.
 assert (A:nth_error [Z.b2z (halt st 7);Z.b2z (halt st 6);Z.b2z (halt st 5);Z.b2z (halt st 4);
  Z.b2z (halt st 3);Z.b2z (halt st 2);Z.b2z (halt st 1);Z.b2z (halt st 0)] (7-u)
   =Some (Z.b2z (halt st (u)))).
 { assert (L:(u<8)%nat) by lia. revert L. generalize (u). intro n.
   do 8 (destruct n;[reflexivity|]);lia. }
 pose proof (proj2 (T _ _ A) 0 ltac:(lia)) as W.
 replace (0+8*1-(Z.of_nat (7-u)+1)*1) with (Z.of_nat u) in W by lia.

 assert (V:PhysicalGuard.read d st 223848 (negb (z mod 2^8 =? 0))).
 { apply (compute _ _ H 223848 1 451 935 (VExprUniOp VUniOr tree) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st).
   change (ev d st tree=value 8 z) in E. rewrite E.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (z mod 2^8 =? 0))))) =
    value 1 (Z.b2z (negb (z mod 2^8 =? 0)))).
   destruct (z mod 2^8 =? 0);reflexivity. }
 pose proof (RobGrant.logical_not _ _ H 223849 453 15 223848 _ ltac:(vm_compute;reflexivity) V) as U.
 unfold take_rename in I0. rewrite (ReadRoute.bit_value _ _ _ _ U),negb_involutive,Z.eqb_eq in I0.
 rewrite <- (Z.mod_pow2_bits_low z 8 (Z.of_nat u)) in W by lia.
 rewrite I0,Z.bits_0 in W. pose proof (proj2 (F _ I)) as B.
 destruct (halt st u);[discriminate|exact B].
Qed.
Lemma drive i : (i<8)%nat -> take_rename st=true -> offer st i=true -> PhysicalGuard.read d st (id (ideal i)) true.
Proof.
 intros I R O. destruct (pins _ I) as (A&B&C&D&E&F&G).
 pose proof (tap_bit _ _ H _ _ _ E) as Y.
 pose proof (RobGrant.logical_not _ _ H _ _ _ _ _ D Y) as T.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ C T (tap_bit _ _ H _ _ _ F)) as U.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ B U (tap_bit _ _ H _ _ _ G)) as V.
 destruct (flag st (id (ideal i)));[exact Y|].
 assert (X:PhysicalGuard.read d st (id (stop i)) true).
 { apply (compute _ _ H _ _ _ _ _ _ A).
   pose proof (RobTally.offered _ _ H i I) as J. rewrite O in J.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in J. rewrite J.
   unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in V. rewrite V. reflexivity. }
 discriminate (eq_trans (eq_sym (ReadRoute.bit_value _ _ _ _ X)) (ReadRoute.bit_value _ _ _ _ (low _ I R))).
Qed.
End Gates.
End StqFastTypeQBPipeStop.
