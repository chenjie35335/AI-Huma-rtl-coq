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
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
Module SqNextEntries.
Fixpoint check a b c t := match t with
 | Leaf k w => if k <? 257568 then check_ff a (Z.to_nat (k-256082)) k w
               else if k <? 259059 then check_ff b (Z.to_nat (k-257568)) k w
                    else check_ff c (Z.to_nat (k-259059)) k w
 | Cat x y => check a b c x && check a b c y && (size y <? 2^32) end.
Definition ok t := check (bank 863) (bank 864) (bank 865) t = true.
Lemma known k w : ok (Leaf k w) -> 0 < w /\ exists p n, located p n k w.
Proof.
  unfold ok. cbn [check]. destruct (k <? 257568);[|destruct (k <? 259059)];
    intro E; destruct (found _ _ _ _ E); split; eauto.
Qed.
Lemma divide a b : ok (Cat a b) -> ok a /\ ok b /\ size b < 2^32.
Proof.
  unfold ok. cbn [check]. rewrite !andb_true_iff,Z.ltb_lt. tauto.
Qed.
Lemma positive t : ok t -> 0 < size t.
Proof.
  induction t as [k w|a A b B];intro H;cbn [size].
  - exact (proj1 (known _ _ H)).
  - destruct (divide _ _ H) as [X [Y _]]. specialize (A X). specialize (B Y). lia.
Qed.
Lemma evaluate d st t : observed d st -> ok t ->
  good d st (size t) (expr t) (pack st t).
Proof.
  intro H. induction t as [k w|a A b B];intro T;cbn [size expr pack].
  - destruct (known _ _ T) as [W [p [n P]]].
    exact (good_tap d st H w (Tap k w None p n) W (conj P eq_refl)).
  - destruct (divide _ _ T) as [X [Y L]].
    exact (LoadAddress.combine d st _ _ _ _ _ _ (positive _ X)
      (conj (positive _ Y) L) (A X) (B Y)).
Qed.
Lemma leaf_bits st t o k w :
  ok t -> at_offset t o = Some (k,w) ->
  0 <= o /\ o + w <= size t /\
  forall j, 0 <= j < w -> Z.testbit (pack st t) (j+o) = Z.testbit (word st k) j.
Proof.
  revert o. induction t as [x y|a A b B];intros o T E;cbn [at_offset] in E;cbn [size pack].
  - destruct (o =? 0) eqn:L;[|discriminate]. apply Z.eqb_eq in L. inversion E;subst.
    split;[lia|]. split;[lia|]. intros. now rewrite Z.add_0_r.
  - destruct (divide _ _ T) as [X [Y _]]. pose proof (positive _ X). pose proof (positive _ Y).
    destruct (o <? size b) eqn:L.
    + destruct (B _ Y E) as [P [Q R]]. split;[lia|]. split;[lia|]. intros j J.
      unfold LoadLogic.parts. rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia.
      exact (R _ J).
    + destruct (A _ X E) as [P [Q R]]. split;[lia|]. split;[lia|]. intros j J.
      unfold LoadLogic.parts. rewrite Z.lor_spec,Z.shiftl_spec by lia.
      rewrite (Z.mod_pow2_bits_high (pack st b)) by lia.
      rewrite Z.mod_pow2_bits_low,orb_false_r by lia.
      replace (j+o-size b) with (j+(o-size b)) by lia. exact (R _ J).
Qed.
Definition rank (l:nat) := nth l [0;7;8;9;10;11;12;13;14;15;1;2;3;4;5;6] 0.
Definition start b l := 256601 + 464 * Z.of_nat b + 29 * rank l.
Definition layout b l :=
 let u := start b l in
(Cat (Cat (Cat (Leaf (u + 28) 1)
   (Cat (Cat (Leaf (u + 5) 32)
   (Leaf (u + 1) 6))
   (Cat (Leaf (u + 25) 6) (Leaf (u + 4) 7))))
   (Cat (Cat (Cat (Leaf (u + 18) 7) (Leaf (u + 16) 1)) (Cat (Leaf (u + 3) 1) (Leaf (u + 2) 1)))
   (Cat (Cat (Leaf (u + 9) 6) (Leaf (u + 11) 3)) (Cat (Leaf (u + 10) 1) (Leaf (u + 17) 1)))))
   (Cat (Cat (Cat (Cat (Leaf (u + 0) 1) (Leaf (u + 12) 7))
   (Cat (Leaf (u + 14) 32)
   (Leaf (u + 24) 7)))
   (Cat (Cat (Leaf (u + 23) 1) (Leaf (u + 27) 6)) (Cat (Leaf (u + 26) 1) (Leaf (u + 19) 3))))
   (Cat (Cat (Cat (Leaf (u + 20) 1) (Leaf (u + 21) 1)) (Cat (Leaf (u + 22) 1) (Leaf (u + 13) 1)))
   (Cat (Cat (Leaf (u + 8) 1) (Leaf (u + 6) 5)) (Cat (Leaf (u + 7) 1) (Leaf (u + 15) 5)))))).
Definition entry st b l := pack st (layout b l).
Lemma width b l : size (layout b l) = 147.
Proof. reflexivity. Qed.
Lemma certified : forallb (fun b => forallb (fun l =>
 check (bank 863) (bank 864) (bank 865) (layout b l)) (seq 0 16)) (seq 0 8) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid b l : (b<8)%nat -> (l<16)%nat -> ok (layout b l).
Proof.
 intros B L. pose proof certified as T.
 rewrite forallb_forall in T. specialize (T b ltac:(apply in_seq;lia)).
 rewrite forallb_forall in T. apply T. apply in_seq;lia.
Qed.
End SqNextEntries.
