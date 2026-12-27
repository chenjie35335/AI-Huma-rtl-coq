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
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutSqNextPins HumaDutSqNextControl HumaDutSqNextWbPins
 HumaDutRetire HumaDutReadTree HumaDutRobFlags HumaDutSqWbd HumaDutLoadAddress.
Import SqNextControl SqNextWbPins LoadLogic.
Module SqNextWb.
Local Opaque SqNextPins.ports ports StqUpdate.all.
Definition completed st q := grab st go q 1 =? 1.
Definition committed st q := ff st q 1 1 =? 1.
Definition live st q := flag st PhysicalGuard.running && negb (fresh st q).
Definition notified st q := SqWbd.wbd st q || completed st q.
Definition accepted st q := committed st q || commit st q.
Definition packed st q t :=
  parts (parts (word st (id (b6 t))) (parts (word st (id (b5 t))) (Z.b2z (notified st q)) 1 1) 1 2)
        (parts (parts (Z.b2z (accepted st q)) (word st (id (b2 t))) 1 1)
               (parts (word st (id (b1 t))) (word st (id (b0 t))) 1 1) 2 2) 3 4.
Definition assembled st q := if live st q then packed st q (route q) else 0.
Lemma values st q :
  cut (assembled st q) 4 1 = Z.b2z (live st q && notified st q) /\
  cut (assembled st q) 3 1 = Z.b2z (live st q && accepted st q).
Proof.
  unfold assembled,packed. destruct (live st q);[|split;reflexivity].
  repeat (rewrite cut_split by lia;
      cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
  repeat rewrite cut_zero by lia. destruct (notified st q),(accepted st q);split;reflexivity.
Qed.
Section Logic.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st).
Local Notation K := (member (row_at cells)).
Lemma old q delta o : latch (row_at cells) q delta o ->
  B (id (StqUpdate.old q delta)) (ff st q delta 1 =? 1).
Proof.
  intros [J [P _]].
  pose proof (StqWrite.flagbit d st H _ P) as R.
  destruct (full _ _ H _ 1 ltac:(lia) P) as [M _].
  unfold ff,flag_of,flag in *. rewrite <- J, (Z.mod_small _ _ M). exact R.
Qed.
Lemma vector q : 0<=q<64 ->
  routed d st -> B 2 (flag st PhysicalGuard.running) ->
  word st (id (bundle (route q))) = assembled st q.
Proof.
  intros Q U R.
  destruct (valid _ Q) as (F & E & Y & X & V & M & O & WD & CM & D & J & W & AA & BB).
  destruct (StqUpdate.valid _ Q) as [A _].
  destruct (SqNextPins.valid _ Q) as (_ & _ & _ & _ & _ & C & _).
  pose proof (old _ _ _ AA) as WE.
  pose proof (old _ _ _ BB) as CE.
  pose proof (gate_or _ _ H _ _ _ _ _ _ _ CM CE (StqWrite.flagbit _ _ H _ C)) as CA.
  pose proof (sample d st H go 64 q ltac:(vm_compute;auto) Q ltac:(lia)) as S.
  assert (WA : B (id (done (route q))) (notified st q)).
  { apply (compute _ _ H _ _ _ _ _ _ WD). unfold ev,RV.resize,RV.cast,ref,node. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in WE. destruct S as [_ SC]. unfold ev in SC. unfold action. rewrite WE,SC.
    change (B (id (StqUpdate.old q 23)) (SqWbd.wbd st q)) in WE.
    unfold notified,SqWbd.wbd,completed.
    destruct (ff st q 23 1 =? 1),(grab st go q 1 =? 1);reflexivity. }
  set (x := if fresh st q then 0 else packed st q (route q)).
  assert (P : G 7 (ref (fields (route q))) x).
  { refine (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia) (StqWrite.flagbit _ _ H _ A) _ _).
    - split;[lia|reflexivity].
    - apply (LoadAddress.combine _ _ 3 4);try lia.
      + apply (LoadAddress.combine _ _ 1 2);try lia.
        * exact (full d st H _ 1 ltac:(lia) F).
        * apply (LoadAddress.combine _ _ 1 1);try lia.
          -- exact (full d st H _ 1 ltac:(lia) E).
          -- exact (ReadTree.good_bit _ _ _ _ WA).
      + apply (LoadAddress.combine _ _ 2 2);try lia.
        * apply (LoadAddress.combine _ _ 1 1);try lia.
          -- exact (ReadTree.good_bit _ _ _ _ CA).
          -- exact (full d st H _ 1 ltac:(lia) Y).
        * apply (LoadAddress.combine _ _ 1 1);try lia.
          -- exact (full d st H _ 1 ltac:(lia) X).
          -- exact (full d st H _ 1 ltac:(lia) V). }
  apply (Stq.result _ _ H _ _ _ _ W).
  unfold assembled,live. destruct (flag st PhysicalGuard.running) eqn:Reset.
  - destruct P as [B1 B2].
    pose proof (Select.mux_value d st H _ _ _ _ _ _ _ _ J ltac:(lia) B1 R B2
      (U _ _ _ (fallback_ok _ Q))) as L.
    assert (Z : G 7 (RV.lit 7 0) 0) by (split;[lia|reflexivity]).
    pose proof (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true x _ W ltac:(lia) R (conj B1 L) Z)) as T.
    unfold x in T. destruct (fresh st q);exact T.
  - assert (Z : G 7 (RV.lit 7 0) 0) by (split;[lia|reflexivity]).
    exact (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ 0 W ltac:(lia) R
      (full _ _ H _ 7 ltac:(lia) M) Z)).
Qed.
Lemma update after q delta o x :
  DutEdge.updates d st after -> 0<=q<64 -> 0<=o<7 ->
  K (bundle (route q)) 7 -> latch (row_at cells) q delta o ->
  word st (id (bundle (route q))) = assembled st q ->
  cut (assembled st q) o 1 = Z.b2z x ->
  (ff after q delta 1 =? 1) = x.
Proof.
  intros N Q O M [J [_ A]] W E.
  destruct (fragment _ _ H _ 7 o 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) M) as [B V].
  pose proof (resize_same d st 1 _ _ ltac:(lia) B V) as R.
  pose proof (N _ _ _ A eq_refl eq_refl _ R) as T0.
  cbn [RV.lhs] in T0. unfold ff,word. rewrite <- J,T0. unfold grab.
  change ((cut (word st (id (bundle (route q)))) o 1 mod 2^1 =? 1) = x).
  rewrite W,E. destruct x;reflexivity.
Qed.
End Logic.
Lemma packed_value start env snapshots j q :
  DutTrace.legal start env snapshots j -> 0<=q<64 ->
  let st := fst (snapshots j) in
  word st (id (bundle (route q))) = assembled st q.
Proof.
  intros L Q st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  apply (vector d st H _ Q).
  - intros f p n U. unfold input_at in U.
    destruct (row_at inputs p n) as [[k w b a e]|] eqn:E; [|contradiction].
    destruct a; [contradiction|]. change (k=f) in U. subst f.
    destruct (B _ _ _ E) as [v [_ V]]. eexists. exact (eq_trans (A _ _ _ E) V).
  - destruct (B _ _ _ Retire.reset_row) as [z [W Z]].
    change (0<=z<2) in W. change (sfind 2 (env j)=value 1 z) in Z.
    assert (R : rd d st 2 = value 1 (Z.b2z (z =? 1))).
    { rewrite <- (show_bit z W). exact (eq_trans (A _ _ _ Retire.reset_row) Z). }
    pose proof (Retire.reset_path d st _ H R) as M.
    unfold flag,word. rewrite (proj2 M). destruct (z =? 1);exact R.
Qed.
Theorem on_trace start env snapshots j q :
  DutTrace.legal start env snapshots (S j) -> 0<=q<64 ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  SqWbd.wbd st q = (live prev q && (SqWbd.wbd prev q || completed prev q)) /\
  committed st q = (live prev q && (committed prev q || commit prev q)).
Proof.
  intros L Q prev st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (valid _ Q) as (_ & _ & _ & _ & _ & _ & B & _ & _ & _ & _ & _ & X & Y).
  pose proof (packed_value _ _ _ _ q (DutEdge.previous _ _ _ _ L) Q) as W.
  destruct (values prev q) as [S C]. split.
  - exact (update d prev H st q 23 4 _ U Q ltac:(lia) B X W S).
  - exact (update d prev H st q 1 3 _ U Q ltac:(lia) B Y W C).
Qed.
End SqNextWb.
