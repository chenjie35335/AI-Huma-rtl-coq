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
Module MatchDecodeBus.
Definition decode_stage := MatchDecode.port.
Definition rename_stage := MatchRename.port.
Definition output_key i := id (dest (decode_stage i)).
Definition high i := 1392-Z.of_nat i*178.
Definition low_tag i := 1368-Z.of_nat i*178.
Definition bus := 
(Cat (Cat (Cat (Cat (Field 119 (Tap 167700 178 (Some 59) 754 37))
     (Field 32 (Tap 167715 32 None 756 258)))
     (Cat (Field 27 (Tap 167700 178 (Some 0) 754 37))
     (Field 119 (Tap 167721 178 (Some 59) 775 1143))))
     (Cat (Cat (Field 32 (Tap 167732 32 None 777 352))
     (Field 27 (Tap 167721 178 (Some 0) 775 1143)))
     (Cat (Field 119 (Tap 167741 178 (Some 59) 775 1144))
     (Field 32 (Tap 167746 32 None 777 353)))))
     (Cat (Cat (Cat (Cat (Field 27 (Tap 167741 178 (Some 0) 775 1144))
     (Field 119 (Tap 167751 178 (Some 59) 775 1145)))
     (Cat (Field 32 (Tap 167754 32 None 777 354))
     (Field 27 (Tap 167751 178 (Some 0) 775 1145))))
     (Cat (Cat (Field 119 (Tap 167757 178 (Some 59) 776 0))
     (Field 32 (Tap 167764 32 None 777 355)))
     (Cat (Field 27 (Tap 167757 178 (Some 0) 776 0))
     (Field 119 (Tap 167766 178 (Some 59) 776 1)))))
     (Cat (Cat (Cat (Field 32 (Tap 167770 32 None 777 356))
     (Field 27 (Tap 167766 178 (Some 0) 776 1)))
     (Cat (Field 119 (Tap 167776 178 (Some 59) 776 2))
     (Field 32 (Tap 167795 32 None 777 357))))
     (Cat (Cat (Field 27 (Tap 167776 178 (Some 0) 776 2))
     (Field 119 (Tap 167802 178 (Some 59) 776 3)))
     (Cat (Field 32 (Tap 167813 32 None 777 358))
     (Field 27 (Tap 167802 178 (Some 0) 776 3))))))).
Definition ps : list nat := [0;754;756;775;776;777]%nat.
Definition row i := nth i MatchDispatch.dispatch MatchDispatch.lane0.
Definition in_key i := MatchLatch.source (row i).
Definition d_ff (i:nat) w k o := Capture.ff w (Tap k w None 863 (Z.to_nat (k-256082)))
   (Tap 330486 1424 (Some o) 778 614).
Definition dkey i := 256307+Z.of_nat i*29.
Definition rkey i := 235506+Z.of_nat i*35.
Definition triple_from k := Source (single k) (single (k+2)) (single (k+4)).
Definition from_queue k := Source (Loc k 11) (Loc k 4) (Loc k 1).
Definition queue_key i := nth i [125735;126009;126313;126581;126870;127168;127430;127744] 0.
Definition cert i :=
  fits bus (high i) (low_tag i)
    (Source (Loc (output_key i) 146) (Loc (output_key i) 122) (Loc (output_key i) 119)) /\
  d_ff i 32 (dkey i) (high i) /\
  d_ff i 6 (dkey i+2) (low_tag i) /\
  d_ff i 3 (dkey i+4) (low_tag i-3) /\
  kept (decode_stage i) = triple_from (dkey i) /\
  incoming (rename_stage i) = triple_from (dkey i) /\
  kept (rename_stage i) = triple_from (rkey i) /\
  incoming (decode_stage i) = from_queue (queue_key i) /\
  row_at cells 577 (495+i) = Some (assignment (in_key i) 212
    (VExprCond (node 2) (op (dest (rename_stage i))) (RV.lit 212 0))) /\
  located 575 (294+i) (id (dest (rename_stage i))) 212.
Lemma certified i : (i<8)%nat -> cert i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma checked_bus : well bus.
Proof. apply (checked ps). vm_compute;reflexivity. Qed.
Lemma width_bus : width_of_tree bus=1424.
Proof. reflexivity. Qed.
Lemma bus_eq : row_at cells 778 614 = Some (assignment 330486 1424
   (VExprCond (node 2) (expr bus) (RV.lit 1424 0))).
Proof. vm_compute;reflexivity. Qed.
Local Opaque bus.
Definition powered a := flag a 2.
Lemma reset start env snapshots j :
  DutTrace.legal start env snapshots j ->
  exists d, observed d (fst (snapshots j)) /\ PhysicalGuard.read d (fst (snapshots j)) 2 (powered (env j)).
Proof.
  intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A K]]]. exists d. split;[exact H|].
  destruct (K _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  unfold powered,flag,word. rewrite Z. pose proof (eq_trans (A _ _ _ Retire.reset_row) Z) as V.
  assert (z=0 \/ z=1) as [-> | ->] by lia;exact V.
Qed.
Lemma mask d st k p n w e x b : observed d st -> PhysicalGuard.read d st 2 b ->
  row_at cells p n=Some (assignment k w (VExprCond (node 2) e (RV.lit w 0))) ->
  0<w -> good d st w e x -> word st k = if b then x else 0.
Proof.
  intros H R T W X. assert (Z:good d st w (RV.lit w 0) 0).
  { split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]. }
  exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ T W R X Z)).
Qed.
Definition decoded st i := packet st (triple_from (dkey i)).
Definition renamed st i := packet st (triple_from (rkey i)).
Definition queued st i := projection (word st (queue_key i)) 11 4.
Definition take_decode st := flag st 177216.
Definition take_rename st := flag st 223849.
Definition cleared : triple := (0,0,0).
Lemma zero a b : projection 0 a b = cleared.
Proof.
  unfold projection,cut,StqWrite.cut,bitSlice. rewrite !Z.shiftr_0_l,!Z.land_0_l. reflexivity.
Qed.
Theorem input_decode start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st:=fst (snapshots j) in
  projection (word st 330486) (high i) (low_tag i) =
    if powered (env j) then if take_decode st then queued st i else decoded st i else cleared.
Proof.
  intros L I st. destruct (reset _ _ _ _ L) as [d [H R]]. fold st in H,R.
  pose proof (evaluate d st bus H checked_bus) as E. rewrite width_bus in E.
  rewrite (mask _ _ _ _ _ _ _ _ _ H R bus_eq ltac:(lia) E).
  destruct (powered _);[|apply zero].
  destruct (certified i I) as (F&_&_&_&K&_&_&X&_).
  assert (S:shape 1424 (high i) (low_tag i)) by (unfold shape,high,low_tag;lia).
  rewrite (project _ _ _ _ _ _ checked_bus width_bus S F).
  change (projection (word st (id (dest (decode_stage i)))) 146 122 =
    if take_decode st then queued st i else decoded st i).
  pose proof (MatchDecode.sample d st _ H I) as A. fold (decode_stage i) in A. rewrite X,K in A. exact A.
Qed.
Theorem input_rename start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st:=fst (snapshots j) in
  MatchLatch.packet (word st (in_key i)) =
    if powered (env j) then if take_rename st then decoded st i else renamed st i else cleared.
Proof.
  intros L I st. destruct (reset _ _ _ _ L) as [d [H R]]. fold st in H,R.
  destruct (certified i I) as (_&_&_&_&_&X&K&_&T&B).
  rewrite (mask _ _ _ _ _ _ _ _ _ H R T ltac:(lia) (PhysicalPc.get d st H _ _ _ _ B)).
  destruct (powered _);[|reflexivity].
  pose proof (MatchRename.sample d st _ H I) as A. fold (rename_stage i) in A. rewrite X,K in A. exact A.
Qed.
End MatchDecodeBus.
