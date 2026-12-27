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
From Huma Require Import HumaDutMatchPort HumaDutMatchFtq HumaDutMatchFtqPorts
  HumaDutMatchFtqView HumaDutStqPack HumaDutStq.
Import MatchPort MatchFtq MatchFtqPorts MatchFtqView.
Module MatchFtqRead.
Local Opaque array.
Definition ftq st i := addr st i 6.
Definition lane st i := pick st 3 (FetchLine.off i).
Definition instruction st i := leaf st (ftq st i) (lane st i).
Theorem read d st i : observed d st -> routed d st -> (i<8)%nat ->
  0<=ftq st i<64 /\ 0<=lane st i<8 /\
  FetchLine.instruction st i = instruction st i.
Proof.
  intros H U I. destruct (cert _ I) as [T [J W]].
  pose proof (address d st H _ 6 (or_intror eq_refl) T) as A.
  pose proof (proj1 (good_tap d st H 3 _ ltac:(lia) J)) as B.
  change (0<=ftq st i<64) in A. change (0<=lane st i<8) in B.
  split; [exact A|]. split; [exact B|].
  assert (Bound:0<=item st (ftq st i)<2^447) by (apply Z.mod_pos_bound;lia).
  pose proof (proj2 (access d st H i 6 447 (StqPack.expr array) (at_slot i) (item st (ftq st i))
    (or_intror eq_refl) ltac:(lia) T W U Bound
    (fun Q => array_shift d st H _ _ A Q))) as E.
  destruct W as (_&_&_&_&R&_).
  change (rd d st (id (result (at_slot i))) = value 447 (item st (ftq st i))) in E.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ R))) in E.
  assert (V: word st (id (result (at_slot i))) = item st (ftq st i)) by
    (unfold word at 1; rewrite E;reflexivity).
  unfold FetchLine.instruction. rewrite (port_key st i I),V.
  exact (line_value _ _ _ A B).
Qed.
End MatchFtqRead.
From Huma Require Import HumaDutMatchReplay HumaDutChecker HumaDutPriority
  HumaDutLoadCore HumaDutLoadDecode.
Module MatchJoint.
Definition common_origin snapshots j i :=
  let st := fst (snapshots (S j)) in
  (LoadLogic.flag st 206619 = true \/ LoadDecode.accepted st = true) ->
  MatchReplay.dispatched snapshots j i = MatchFtqRead.instruction (fst (snapshots j)) i.
Theorem reduction start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  (PhysicalChecker.matching prev st i <-> common_origin snapshots j i).
Proof.
  intros L prev st i E. destruct (Stq.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H U]].
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  pose proof (proj2 (proj2 (MatchFtqRead.read d prev i H U I))) as A.
  unfold prev,st,i. rewrite (MatchReplay.reduction _ _ _ _ L E).
  unfold MatchReplay.instruction_path,MatchReplay.at_cycle,common_origin in *.
  unfold prev,i in A. rewrite A. reflexivity.
Qed.
End MatchJoint.
