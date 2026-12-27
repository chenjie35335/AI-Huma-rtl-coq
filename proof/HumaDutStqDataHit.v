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
From Huma Require Import HumaDutStqDataRows HumaDutStqDataMux HumaDutStqDataMatch
  HumaDutStqDataPort0 HumaDutStqDataPort1 HumaDutStqDataPort2.
Import StqDataRows StqDataMux StqDataMatch.
Module StqDataHit.
Local Opaque stages_list circuits StqUpdate.all.
Definition source_std st s :=
  Std (flag_of st (valid_id s)) (word st (id (slot_id s))) (word st (id (rob_id s)))
    (flag_of st (phase_id s)) (source_word st s mod 2^32).
Definition rob st q := word st (id (old q 15)).
Definition phase st q := flag_of st (old q 14).
Definition ports st := [source_std st src0;source_std st src1;source_std st src2].
Definition write st q :=
  if flag_of st (alloc (port_at q)) then Some 0
  else sd_port q (rob st q) (phase st q) (ports st).
Section Run.
Variables d st:State.
Hypothesis H: observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma slot_eq s q k : 0 <= q < 64 -> at_pin (slot_id s) 6 -> drives k 1 (slot_test s q) ->
  B (id k) (word st (id (slot_id s)) =? q).
Proof.
  intros Q A E. destruct (full _ _ H _ 6 ltac:(lia) A) as [T V].
  apply (compute _ _ H _ _ _ _ _ _ E).
  unfold ev,slot_test,RV.resize,RV.cast in *. destruct (q =? 0) eqn:Y;
    cbn [evalExpr sfbits];rewrite V.
  - apply Z.eqb_eq in Y. subst q.
    set (x:=word st (id (slot_id s))) in *.
    change (value 1 (Z.land ((Z.b2z (x mod 2^6 =? 0) mod 2^1) mod 2^1) 1)
      = value 1 (Z.b2z (x =? 0))).
    rewrite (Z.mod_small _ _ T). destruct (x =? 0);reflexivity.
  - set (x:=word st (id (slot_id s))) in *.
    change (value 1 (Z.land ((Z.b2z (x mod 2^6 =? q mod 2^6) mod 2^1) mod 2^1) 1)
      = value 1 (Z.b2z (x =? q))).
    rewrite (Z.mod_small _ _ T),(Z.mod_small q (2^6) Q). destruct (x =? q);reflexivity.
Qed.
Lemma rob_eq a b k : at_pin a 7 -> at_pin b 7 ->
  drives k 1 (VExprBinOp VBinEq (ref a) (ref b)) ->
  B (id k) (word st (id a) =? word st (id b)).
Proof.
  intros A C E. destruct (full _ _ H _ 7 ltac:(lia) A) as [T U].
  destruct (full _ _ H _ 7 ltac:(lia) C) as [W V].
  apply (compute _ _ H _ _ _ _ _ _ E).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite U,V.
  set (x:=word st (id a)) in *. set (y:=word st (id b)) in *.
  change (value 1 (Z.land ((Z.b2z (x mod 2^7 =? y mod 2^7) mod 2^1) mod 2^1) 1)
    = value 1 (Z.b2z (x =? y))).
  rewrite (Z.mod_small _ _ T),(Z.mod_small _ _ W). destruct (x =? y);reflexivity.
Qed.
Lemma phase_eq a b k : at_pin a 1 -> at_pin b 1 ->
  drives k 1 (VExprBinOp VBinEq (ref a) (ref b)) ->
  B (id k) (Bool.eqb (flag_of st a) (flag_of st b)).
Proof.
  intros A C E. pose proof (StqWrite.flagbit _ _ H _ A) as U.
  pose proof (StqWrite.flagbit _ _ H _ C) as V.
  apply (compute _ _ H _ _ _ _ _ _ E).
  unfold ev,RV.resize,RV.cast,ref,node. cbn [evalExpr sfbits].
  unfold PhysicalGuard.read in U,V. rewrite U,V.
  destruct (flag_of st a),(flag_of st b);reflexivity.
Qed.
Lemma hit q s h t : 0 <= q < 64 -> src_ok s -> at_pin h 1 ->
  verified (row_at cells) q s h t ->
  flag_of st h = sd_hit q (rob st q) (phase st q) (source_std st s).
Proof.
  intros Q [V [A [B1 [C _]]]] P (R & F & X & Y & Z & L & O & T).
  pose proof (conjunction _ _ H _ _ _ _ _ L (StqWrite.flagbit _ _ H _ V)
    (slot_eq _ _ _ Q A X)) as W.
  pose proof (conjunction _ _ H _ _ _ _ _ O W (rob_eq _ _ _ B1 R Y)) as J.
  pose proof (conjunction _ _ H _ _ _ _ _ T J (phase_eq _ _ _ C F Z)) as G.
  pose proof (StqWrite.flagbit _ _ H _ P) as D.
  change (B (id h) (sd_hit q (rob st q) (phase st q) (source_std st s))) in G.
  unfold PhysicalGuard.read in G,D. rewrite D in G.
  destruct (flag_of st h),(sd_hit q (rob st q) (phase st q) (source_std st s));try reflexivity;discriminate G.
Qed.
Lemma write_eq q : 0 <= q < 64 -> data_in st (port_at q) = write st q.
Proof.
  intro Q. rewrite (muxes _ _ H _ Q). unfold selected,write,winner.
  destruct (StqDataRows.valid _ Q) as [A [B1 [C _]]].
  destruct sources as [X [Y Z]].
  rewrite (hit _ _ _ _ Q X A (from_list _ _ _ _ checked_port0 Q)),
    (hit _ _ _ _ Q Y B1 (from_list _ _ _ _ checked_port1 Q)),
    (hit _ _ _ _ Q Z C (from_list _ _ _ _ checked_port2 Q)).
  unfold sd_port,ports. cbn [fold_left]. unfold select_data.
  destruct (sd_hit q (rob st q) (phase st q) (source_std st src2)),
    (sd_hit q (rob st q) (phase st q) (source_std st src1)),
    (sd_hit q (rob st q) (phase st q) (source_std st src0));reflexivity.
Qed.
End Run.
End StqDataHit.
