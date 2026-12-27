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
Module MatchPipeEdge.
Definition r_ff w k i o := Capture.ff w (Tap k w None 848 (Z.to_nat (k-234641)))
  (Tap (in_key i) 212 (Some o) 577 (495+i)).
Lemma regs i : (i<8)%nat ->
  r_ff 32 (rkey i) i 180 /\ r_ff 6 (rkey i+2) i 118 /\ r_ff 3 (rkey i+4) i 115.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma capture d st after k w a b p m o q n :
  observed d st -> DutEdge.updates d st after ->
  Capture.ff w (Tap k w None p m) (Tap a b (Some o) q n) -> b<>4 ->
  slice after (single k) w = cut (word st a) o w.
Proof.
  intros H U T B. pose proof (Capture.capture _ _ _ H U _ _ _ T) as E.
  destruct T as [_ [W [J _]]].
  unfold Capture.len,Capture.shifted in J. unfold Capture.sample,Capture.shifted in E.
  cbn [offset size] in J,E. rewrite (proj2 (Z.eqb_neq _ _) B),andb_false_r in E,J.
  pose proof (proj1 (good_tap _ _ H w _ W J)) as X.
  change (word after k = pick st w (Tap a b (Some o) q n)) in E.
  change (StqWrite.cut (word after k) 0 w = pick st w (Tap a b (Some o) q n)).
  rewrite StqWrite.cut_zero by lia. rewrite E. exact (Z.mod_small _ _ X).
Qed.
Theorem decode start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let st:=at_cycle snapshots j in
  decoded (at_cycle snapshots (S j)) i =
  if powered (env j) then if take_decode st then queued st i else decoded st i else cleared.
Proof.
  intros L I st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (certified i I) as [_ [A [B [C _]]]].
  unfold st,at_cycle. rewrite <- (input_decode _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
  unfold decoded,packet,triple_from,projection. cbn [inst group slot].
  rewrite (capture _ _ _ _ _ _ _ _ _ _ _ _ H U A ltac:(lia)),
    (capture _ _ _ _ _ _ _ _ _ _ _ _ H U B ltac:(lia)),
    (capture _ _ _ _ _ _ _ _ _ _ _ _ H U C ltac:(lia)). reflexivity.
Qed.
Theorem rename start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let st:=at_cycle snapshots j in
  renamed (at_cycle snapshots (S j)) i = MatchLatch.packet (word st (in_key i)).
Proof.
  intros L I st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (regs _ I) as [A [B C]].
  unfold st,at_cycle,renamed,packet,triple_from. cbn [inst group slot].
  rewrite (capture _ _ _ _ _ _ _ _ _ _ _ _ H U A ltac:(lia)),
    (capture _ _ _ _ _ _ _ _ _ _ _ _ H U B ltac:(lia)),
    (capture _ _ _ _ _ _ _ _ _ _ _ _ H U C ltac:(lia)). reflexivity.
Qed.
Definition origin := option nat.
Fixpoint decode_time (env:nat->State) snapshots j :=
  match j with
  | O => None
  | S h => if powered (env h) then
      if take_decode (at_cycle snapshots h) then Some h else decode_time env snapshots h
    else None
  end.
Fixpoint rename_time (env:nat->State) snapshots j :=
  match j with
  | O => None
  | S h => if powered (env h) then
      if take_rename (at_cycle snapshots h) then decode_time env snapshots h else rename_time env snapshots h
    else None
  end.
Definition packet_at snapshots i (o:origin) :=
  match o with Some j => queued (at_cycle snapshots j) i | None => cleared end.
Lemma begin_reset start env snapshots j : DutTrace.legal start env snapshots j ->
  powered (env O)=false.
Proof.
  intros (m & ins & outs & rs & M & D & O1 & R1 & _ & [_ Q] & _).
  change (sfind 2 (env O)=value 1 0) in Q. unfold powered,flag,word. now rewrite Q.
Qed.
Theorem decode_replay start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  decoded (at_cycle snapshots (S j)) i = packet_at snapshots i (decode_time env snapshots (S j)).
Proof.
  intros L I. induction j as [|j IH].
  - rewrite (decode _ _ _ _ _ L I). cbn [decode_time]. rewrite (begin_reset _ _ _ _ L). reflexivity.
  - rewrite (decode _ _ _ _ _ L I), (IH (DutEdge.previous _ _ _ _ L)).
    cbn [decode_time]. destruct (powered (env (S j))), (take_decode (at_cycle snapshots (S j)));reflexivity.
Qed.
Theorem replay start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  MatchLatch.packet (word (at_cycle snapshots j) (in_key i)) =
    packet_at snapshots i (rename_time env snapshots (S j)).
Proof.
  intros L I. induction j as [|j IH].
  - unfold at_cycle. rewrite (input_rename _ _ _ _ _ L I). cbn [rename_time].
    rewrite (begin_reset _ _ _ _ L). reflexivity.
  - unfold at_cycle at 1. rewrite (input_rename _ _ _ _ _ L I). fold (at_cycle snapshots (S j)).
    rewrite (decode_replay _ _ _ _ _ L I),(rename _ _ _ _ _ L I),(IH (DutEdge.previous _ _ _ _ L)).
    cbn [rename_time]. destruct (powered (env (S j))), (take_rename (at_cycle snapshots (S j)));reflexivity.
Qed.
End MatchPipeEdge.
