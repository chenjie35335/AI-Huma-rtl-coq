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
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchPort HumaDutPclenBank HumaDutNpc HumaDutMatchFtqRead HumaDutStq.
Import MatchPort PclenBank MatchFtqRead.
From Huma Require Import HumaDutPclenRead HumaDutStqUpdate HumaDutMatchFtqLatch.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutLoadAddress HumaDutPclenLatch.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutPclenBus.
Import MatchFtqMask MatchFtqEdge PclenRead PclenLatch PclenBus.
From Huma Require Import HumaDutPclenEdge HumaDutMatchFtqOrigin HumaDutMatchReplay.
Import MatchReplay MatchFtqOrigin.
From Huma Require Import HumaDutReadRoute HumaDutPclenOrigin.
From Huma Require Import HumaDutPclenFront HumaDutNpcNextHistory.
Import PclenFront.
Module PclenHold.
Lemma step seed env snapshots j :
  DutTrace.legal seed env snapshots (S j) ->
  let old := at_cycle snapshots j in let st := at_cycle snapshots (S j) in
  word st 260477 = if flag old 2 then payload old else 0.
Proof.
  intros L old st.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [I D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (R : rd d old 2 = value 1 z) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
  assert (E : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [->| ->] by lia;[exists false|exists true];reflexivity. }
  destruct E as [b ->].
  pose proof (EdgeRetire.capture p old st 260477 8 276429 865 1418 131 141 P U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
  assert (J:word st 260477 = word old 276429) by (unfold word;now rewrite C).
  rewrite J, (ReadRoute.bit_value d old 2 b R).
  assert (O:good d old 8 (RV.lit 8 0) 0) by (split;[lia|reflexivity]).
  exact (same d old _ _ _ (LoadLogic.mux d old H 276429 131 141 8 2 packet (RV.lit 8 0)
    b (payload old) 0 ltac:(vm_compute;reflexivity) ltac:(lia) R
    (outputs d old H 0 ltac:(vm_compute;reflexivity)) O)).
Qed.
(* Trace only the selected halfword back through the hold register.
   No FIFO fact is needed on bypass or reset. *)
Fixpoint origin (snapshots:nat->IFF) j l : Prop :=
  let curr := at_cycle snapshots j in
  if live curr then bypass curr = false -> fifo curr l = 0
  else match j with
    | O => held curr l = 0
    | S k => flag (at_cycle snapshots k) 2 = true -> origin snapshots k l
    end.
Theorem trace seed env snapshots j l :
  DutTrace.legal seed env snapshots j -> 0<=l<8 ->
  origin snapshots j l -> lane_bit (payload (at_cycle snapshots j)) l = 0.
Proof.
  intros L B. induction j as [|j IH];intro A;
    destruct (Frame.at_edge _ _ _ _ L) as [d H];
    match goal with |- lane_bit (payload ?st) _ = _ => apply (proj2 (PclenFront.lane d st l H B)) end;unfold feed;cbn [origin] in A.
  - destruct (live (at_cycle snapshots 0));[destruct (bypass _) eqn:E;auto|exact A].
  - destruct (live (at_cycle snapshots (S j)));[destruct (bypass _) eqn:E;auto|].
    unfold held. rewrite (step _ _ _ _ L),bitSlice_alt by lia. unfold bitSlice'.
    replace (l+1-l) with 1 by lia. rewrite <- Z.shiftr_div_pow2 by lia.
    destruct (flag (at_cycle snapshots j) 2) eqn:X.
    + apply IH;[exact (DutEdge.previous _ _ _ _ L)|auto].
    + rewrite Z.shiftr_0_l. reflexivity.
Qed.
Definition source snapshots j i :=
  let old := at_cycle snapshots j in
  exists h, last_write snapshots j (ftq old i) h /\ origin snapshots h (MatchFtqRead.lane old i).
Theorem fixed seed env snapshots j i :
  DutTrace.legal seed env snapshots j -> (i<8)%nat ->
  source snapshots j i -> word (at_cycle snapshots j) (Npc.rvc i) = 0.
Proof.
  intros L I (h & W & X). apply (PclenOrigin.fixed _ _ _ _ _ L I).
  exists h. split;[exact W|].
  destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  pose proof (proj1 (proj2 (PclenRead.read d _ _ H U I))) as A.
  destruct j; [destruct W as [W _];lia|].
  exact (trace _ _ _ _ _ (NpcNextHistory.earlier _ _ _ _ h L ltac:(destruct W as [W _];lia)) A X).
Qed.
End PclenHold.
