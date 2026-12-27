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
Module StqFastTypeQBPack.
Import StqFastTypeQBPrefix ExLoadBits.
Definition validity i:=nth i [(ReadZero.L 153901 543 777);(ReadZero.L 154539 586 121);(ReadZero.L 155190 619 256);(ReadZero.L 155863 620 644);(ReadZero.L 156620 621 734);(ReadZero.L 157301 623 108);(ReadZero.L 158028 640 18);(ReadZero.L 158619 641 476)] (ReadZero.L 0 0 0).
Definition entry i:=nth i [(ReadZero.L 125709 378 462);(ReadZero.L 125986 378 464);(ReadZero.L 126293 378 466);(ReadZero.L 126555 378 468);(ReadZero.L 126867 378 470);(ReadZero.L 127147 378 472);(ReadZero.L 127420 378 474);(ReadZero.L 127728 378 476)] (ReadZero.L 0 0 0).
Definition accepted_pin i:=nth i [(ReadZero.L 153897 540 458);(ReadZero.L 154534 584 857);(ReadZero.L 155185 586 122);(ReadZero.L 155860 619 257);(ReadZero.L 156614 620 645);(ReadZero.L 157296 621 735);(ReadZero.L 158022 623 109);(ReadZero.L 158608 640 19)] (ReadZero.L 0 0 0).
Definition group:=Select.tree 1 (node 158619) (node 158028) (node 157301) (node 156620) (node 155863) (node 155190) (node 154539) (node 153901).
Definition lane st i:=flag st (id (validity i)).
Lemma links i : (i<8)%nat ->
 atwidth (entry i) 1 /\ drives (accepted_pin i) 1 (VExprUniOp VUniNeg (RV.resize 1 (op (dropped i)))) /\
 drives (validity i) 1 (VExprBinOp VBinBAnd (op (entry i)) (op (accepted_pin i))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Section Valid.
Context {d st} (H:observed d st).
Lemma available i : (i<8)%nat -> lane st i=true -> drop st i=false.
Proof.
 intro I. destruct (links _ I) as [E [N A]]. destruct (muxes _ I) as [D _].
 pose proof (LoadLogic.gate_neg _ _ H _ _ _ _ _ N (tap_bit _ _ H _ _ _ D)) as V.
 pose proof (LoadLogic.gate_and _ _ H _ _ _ _ _ _ _ A (tap_bit _ _ H _ _ _ E) V) as B.
 unfold lane,drop. rewrite (ReadRoute.bit_value _ _ _ _ B),andb_true_iff,negb_true_iff. tauto.
Qed.
Lemma pack : models d st 8 group (fun i=>lane st (Z.to_nat i)).
Proof.
 assert (F:forall i,(i<8)%nat -> Select.good d st 1 (op (validity i)) (Z.b2z (lane st i))).
 { intros i I. destruct (links _ I) as [_ [_ A]].
   split;[destruct (lane _ _);cbn;lia|exact (tap_bit _ _ H _ _ _ (ReadZero.width_of _ _ _ A))]. }
 destruct (Select.packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
   (F 7%nat ltac:(lia)) (F 6%nat ltac:(lia)) (F 5%nat ltac:(lia)) (F 4%nat ltac:(lia))
   (F 3%nat ltac:(lia)) (F 2%nat ltac:(lia)) (F 1%nat ltac:(lia)) (F 0%nat ltac:(lia))) as (_&_&z&E&T).
 exists z. split;[exact E|]. intros i I.
 assert (A:nth_error [Z.b2z (lane st 7);Z.b2z (lane st 6);Z.b2z (lane st 5);Z.b2z (lane st 4);
  Z.b2z (lane st 3);Z.b2z (lane st 2);Z.b2z (lane st 1);Z.b2z (lane st 0)] (7-Z.to_nat i)
   =Some (Z.b2z (lane st (Z.to_nat i)))).
 { assert (J:(Z.to_nat i<8)%nat) by lia. revert J. generalize (Z.to_nat i). intro n.
   do 8 (destruct n;[reflexivity|]);lia. }
 pose proof (proj2 (T _ _ A) 0 ltac:(lia)) as W.
 replace (0+8*1-(Z.of_nat (7-Z.to_nat i)+1)*1) with i in W by lia.
 rewrite W. destruct (lane st (Z.to_nat i));reflexivity.
Qed.
End Valid.
Lemma mux d st w ctl a b (c:bool) x y :
 PhysicalGuard.read d st ctl c -> models d st w a x -> models d st w b y ->
 models d st w (VExprCond (node ctl) a b) (if c then x else y).
Proof.
 intros C [u [A X]] [v [B Y]]. exists (if c then u else v). split.
 - unfold ev. cbn [evalExpr]. fold (ev d st). rewrite A,B.
   unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read in C. rewrite C. destruct c;reflexivity.
 - destruct c;assumption.
Qed.
Lemma relay d st l w e x : observed d st -> 0<w -> drives l w e ->
 models d st w e x -> models d st w (op l) x.
Proof.
 intros H W T X. exact (referenced d st H _ _ _ (ReadZero.width_of _ _ _ T) (drive d st H _ _ _ _ W T X)).
Qed.
End StqFastTypeQBPack.
