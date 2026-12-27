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
Module StqTrace.
Local Opaque array.
Definition bus i := nth i [channel0;channel1;channel2;channel3;
  channel4;channel5;channel6;channel7] channel0.
Definition lane := StqLanes.get.
Lemma cert i : (i < 8)%nat -> StqRead.cert (bus i) (lane i).
Proof.
  destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];intro N;
    [exact channel0_ok|exact channel1_ok|exact channel2_ok|exact channel3_ok|
     exact channel4_ok|exact channel5_ok|exact channel6_ok|exact channel7_ok|lia].
Qed.
Definition qid st i := StqRead.index st (bus i).
Definition ff st q delta n := word st (base q + delta) mod 2^n.
Definition inhibit st q := ff st q 19 1 =? 1.
Definition lrsc st q := ff st q 8 1 =? 1.
Definition sc_pass st q := ff st q 18 1 =? 1.
Definition func st q := ff st q 6 2.
Definition pa st q := ff st q 12 32.
Definition operand st q := ff st q 2 32.
Definition active st i :=
  let q := qid st i in
  cm st (lane i) && negb (flush st) && negb (inhibit st q) &&
    (negb (lrsc st q) || sc_pass st q).
Definition signals st i :=
  let q := qid st i in
  0 <= q < 64 /\
  prior st i st_en st_en_in = Z.b2z (active st i) /\
  prior st i st_width st_width_in = HumaStore.width (func st q) /\
  prior st i st_addr st_addr_in = pa st q /\
  prior st i st_data st_data_in = operand st q.
Theorem on_trace env0 env snapshots j i :
  DutTrace.legal env0 env snapshots j -> (i < 8)%nat -> signals (fst (snapshots j)) i.
Proof.
  intros L N. set (st:=fst (snapshots j)).
  destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (StqRead.read _ _ H U _ _ (cert _ N)) as [B R].
  fold st in B,R. fold (qid st i) in B,R.
  pose proof (fields _ B) as T. unfold StqArray.layout in T. rewrite !andb_true_iff in T.
  destruct T as [[[[[X Y] S] A] D] F].
  destruct (StqLanes.on_trace _ _ _ _ _ L N) as [E [W [P V]]]. fold st in E,W,P,V.
  unfold signals. rewrite E,W,P,V. split;[exact B|].
  unfold active,enable,flagbit,sizecode,addr,data.
  fold (lane i). cbv [pick field offset key]. rewrite R.
  rewrite (field_value st _ _ _ _ 1 B X ltac:(lia) ltac:(lia)),
    (field_value st _ _ _ _ 1 B Y ltac:(lia) ltac:(lia)),
    (field_value st _ _ _ _ 1 B S ltac:(lia) ltac:(lia)),
    (field_value st _ _ _ _ 32 B A ltac:(lia) ltac:(lia)),
    (field_value st _ _ _ _ 32 B D ltac:(lia) ltac:(lia)),
    (field_value st _ _ _ _ 2 B F ltac:(lia) ltac:(lia)).
  repeat split;reflexivity.
Qed.
End StqTrace.
Print Assumptions StqTrace.on_trace.
