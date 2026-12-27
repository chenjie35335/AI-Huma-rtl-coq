From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
Module SqGates.
Definition cmp i := nth i [Pin 114684 218 301;Pin 114690 309 225;Pin 114697 316 52;
  Pin 114703 322 749;Pin 114709 325 196;Pin 114715 329 478;
  Pin 114721 334 158;Pin 114677 339 318] zero_pin.
Definition wb i := nth i [Pin 114541 218 300;Pin 114553 218 704;Pin 114567 219 88;
  Pin 114584 219 493;Pin 114604 219 900;Pin 114627 220 323;
  Pin 114654 220 734;Pin 114679 221 171] zero_pin.
Definition skip i := nth i [Pin 114682 302 753;Pin 114688 302 754;Pin 114694 302 755;
  Pin 114701 302 756;Pin 114707 302 757;Pin 114713 302 758;Pin 114719 302 759] zero_pin.
Definition earlier_wb i := nth i [Pin 114538 306 473;Pin 114551 306 475;
  Pin 114565 306 476;Pin 114582 306 477;Pin 114602 306 478;
  Pin 114625 306 479;Pin 114651 306 480] zero_pin.
Definition earlier_cmp i := nth i [Pin 114685 306 474;Pin 114691 316 54;
  Pin 114698 322 751;Pin 114704 325 198;Pin 114710 329 480;
  Pin 114716 334 160;Pin 114722 339 320] zero_pin.
Definition prefix i := flat_map (fun n => [earlier_wb n;earlier_cmp n]) (seq 0 i).
Definition cert i :=
  drives (wb i) 1 (wb_expr i) /\
  drives (cmp i) 1 (VExprBinOp VBinEq (tap_expr 6 (StqRead.idx (bus i))) (ref (expected i))) /\
  map fst (gates (dec i)) = cmp i :: wb i :: prefix i.
Definition prefix_cert i :=
  drives (skip i) 1 (VExprUniOp VUniNot (ref (candidate (dec i)))) /\
  drives (earlier_wb i) 1 (Npc.either (id (skip i)) (id (wb i))) /\
  drives (earlier_cmp i) 1 (Npc.either (id (skip i)) (id (cmp i))).
Lemma certified i : (i<8)%nat -> cert i.
Proof. do 8 (destruct i; [intro;vm_compute;repeat split;reflexivity|]). lia. Qed.
Lemma prefix_certified i : (i<7)%nat -> prefix_cert i.
Proof. do 7 (destruct i; [intro;vm_compute;repeat split;reflexivity|]). lia. Qed.
Local Opaque wb cmp skip earlier_wb earlier_cmp expected.
Definition aligned st i := qid st i =? position st i.
Definition complete st i := wbd st (qid st i).
Definition before st i := prefix_ok (wbd st) (start st) (earlier st i).
Definition all_set st := forallb (fun p => flag st (id p)).
Section Logic.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma qualify i : (i<8)%nat ->
  B (id (cmp i)) (aligned st i) /\ B (id (wb i)) (complete st i).
Proof.
  intro N. destruct (certified _ N) as [W [C _]].
  split.
  - destruct (good_tap d st H 6 _ ltac:(lia) (proj1 (StqTrace.cert i N))) as [X E].
    fold (StqRead.index st (bus i)) in X,E. fold (qid st i) in X,E.
    pose proof (expected_logic d st H i N) as V.
    assert (Y : 0 <= position st i < 64) by
      (unfold position,start;rewrite cursor_n_st;unfold ptr;apply Z.mod_pos_bound;lia).
    apply (compute _ _ H _ _ _ _ _ _ C).
    unfold ev,RV.resize,RV.cast,ref,node. cbn [evalExpr]. unfold ev in E. unfold rd in V. rewrite E,V.
    set (x:=qid st i) in *. set (y:=position st i) in *.
    change (value 1 (Z.land ((Z.b2z (x mod 64 =? y mod 64) mod 2) mod 2) 1)
      = value 1 (Z.b2z (x =? y))).
    rewrite (Z.mod_small x 64 X),(Z.mod_small y _ Y). destruct (x =? y);reflexivity.
  - pose proof (SqWbd.selected d st i (wb i) H N W) as R.
    unfold complete. rewrite <- R. apply (tap_bit _ _ H _ (pg (wb i)) (ix (wb i))).
    unfold located. unfold drives in W. rewrite W. split;reflexivity.
Qed.
End Logic.
End SqGates.
