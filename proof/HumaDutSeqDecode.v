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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
Module SeqDecode.
(* The decode priority here follows the actual reference muxes. The
   individual taken/privilege decisions matter only on control opcodes. *)
Definition redirect st x :=
  let k := LoadHistory.key x in
  if 0x30200073 =? x then flag st 74196 else
  if 0x10200073 =? x then flag st 73407 else
  if 28771 =? k then flag st 7125 else
  if 24675 =? k then flag st 6923 else
  if 20579 =? k then flag st 6695 else
  if 16483 =? k then flag st 6467 else
  if 4195 =? k then flag st 6240 else
  if 99 =? k then flag st 6012 else
  if 103 =? k then flag st 4398 else
    (111 =? LoadHistory.opcode x) && flag st 215170.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma match32 k p n c e x :
  row_at cells p n = Some (eqn k (test (RV.lit 32 c) e)) ->
  ev d st e = value 32 x -> 0 <= c < 2^32 -> 0 <= x < 2^32 ->
  B k (c =? x).
Proof.
  intros T A C X. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((c mod 2^32) =? (x mod 2^32))))) =
          value 1 (Z.b2z (c =? x))).
  rewrite (Z.mod_small _ _ C),(Z.mod_small _ _ X). destruct (c =? x);reflexivity.
Qed.
Lemma jal : B 211242 (111 =? LoadHistory.opcode (word st 209152)).
Proof.
  destruct (good_tap _ _ H 7 (Tap 209152 32 (Some 0) 197 62) ltac:(lia)
    ltac:(vm_compute; repeat constructor;discriminate)) as [D A].
  pose proof (join_value d st 25 7 (RV.lit 25 0) LdClass.opcode 0 _ ltac:(lia) ltac:(lia) eq_refl A) as J.
  unfold parts in J. rewrite !Zmod_0_l, Z.shiftl_0_l,Z.lor_0_l, (Z.mod_small _ _ D) in J by lia.
  apply (match32 211242 198 159 111 LdClass.short _ ltac:(vm_compute;reflexivity) J);[lia|].
  split; [exact (proj1 D)|exact (Z.lt_trans _ _ (2^32) (proj2 D) ltac:(lia))].
Qed.
Lemma mux k p n q a pa na b x z :
  row_at cells p n = Some (assignment k 1 (VExprCond (node q) (node a) (node b))) ->
  located pa na a 1 -> B q x -> B b z -> B k (if x then flag st a else z).
Proof. intros T L X Z0. exact (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ T X (tap_bit _ _ H _ _ _ L) Z0). Qed.
Lemma decoded : B 74258 (redirect st (word st 209152)).
Proof.
  destruct (get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D X].
  pose proof (match32 209472 198 120 0x30200073 (node 209152) _ ltac:(vm_compute;reflexivity) X ltac:(lia) D) as M.
  pose proof (match32 209487 198 121 0x10200073 (node 209152) _ ltac:(vm_compute;reflexivity) X ltac:(lia) D) as S.
  pose proof (gate_and _ _ H 1645 481 923 211242 215170 _ _ ltac:(vm_compute;reflexivity) jal
    (tap_bit _ _ H 215170 478 199 ltac:(vm_compute;auto))) as X1645.
  pose proof (decode_eq _ _ H 209793 198 158 103 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209793.
  pose proof (mux 5184 827 148 209793 4398 827 4 1645 _ _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209793 X1645) as X5184.
  pose proof (decode_eq _ _ H 209777 198 157 99 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209777.
  pose proof (mux 6115 827 566 209777 6012 827 429 5184 _ _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209777 X5184) as X6115.
  pose proof (decode_eq _ _ H 209772 198 156 4195 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209772.
  pose proof (mux 6344 827 876 209772 6240 827 773 6115 _ _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209772 X6115) as X6344.
  pose proof (decode_eq _ _ H 209769 198 155 16483 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209769.
  pose proof (mux 6570 828 147 209769 6467 828 43 6344 _ _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209769 X6344) as X6570.
  pose proof (decode_eq _ _ H 209754 198 154 20579 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209754.
  pose proof (mux 6799 828 459 209754 6695 828 354 6570 _ _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209754 X6570) as X6799.
  pose proof (decode_eq _ _ H 209749 198 153 24675 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209749.
  pose proof (mux 7027 828 789 209749 6923 828 678 6799 _ _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209749 X6799) as X7027.
  pose proof (decode_eq _ _ H 209744 198 152 28771 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209744.
  pose proof (mux 7200 829 881 209744 7125 829 307 7027 _ _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209744 X7027) as X7200.
  pose proof (mux 73448 830 870 209487 73407 830 390 7200 _ _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) S X7200) as X73448.
  pose proof (mux 74258 831 427 209472 74196 831 151 73448 _ _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) M X73448) as X74258.
  unfold hit in X74258. rewrite LoadHistory.canonical in X74258. exact X74258.
Qed.
Lemma branch_gate :
  PhysicalGuard.active st -> word st 208728 = 0 -> word st 99521 = 0 ->
  word st 98991 = Z.b2z (redirect st (word st 209152)).
Proof.
  intros A I N. pose proof (NpcFetch.normal_fetch d st H A I N) as Fetch.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as F.
  pose proof (tap_bit _ _ H 99521 831 429 ltac:(vm_compute;auto)) as E.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as Q.
  assert (V : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
  pose proof (gate_and _ _ H 98959 832 207 209125 74258 _ _ ltac:(vm_compute;reflexivity) F decoded) as G.
  pose proof (gate_or _ _ H 98967 832 343 99521 98959 _ _ ltac:(vm_compute;reflexivity) E G) as U.
  pose proof (gate_and _ _ H 98983 832 475 104581 98967 _ _ ltac:(vm_compute;reflexivity) V U) as W.
  pose proof (gate_or _ _ H 98991 833 89 208728 98983 _ _ ltac:(vm_compute;reflexivity) Q W) as Y.
  unfold flag at 1 2 3 in Y. rewrite I,N,Fetch in Y.
  unfold word at 1. rewrite (proj2 (PhysicalGuard.field _ _ _ _ Y)). reflexivity.
Qed.
End Run.
End SeqDecode.
