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
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
Module NpcNextMux.
Definition even x := x/2*2.
Definition jr := join 32 1 (tap_expr 31 (Tap 212477 32 (Some 1) 826 343)) (RV.lit 1 0).
Definition jump st x :=
  if 103 =? LoadHistory.key x then even (word st 212477) else word st 227995.
Definition dest st x (t:bool) := if t then jump st x else word st 104617.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (Select.good d st 32).
Local Notation B := (PhysicalGuard.read d st).
Local Notation F := (flag st).
Let x := word st 209152.
Lemma indirect : G jr (even (word st 212477)).
Proof.
  destruct (Bus.good_tap d st H 31 (Tap 212477 32 (Some 1) 826 343) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as [U X].
  change (0 <= bitSlice (word st 212477) 1 32 < 2^31) in U.
  pose proof (proj1 (get _ _ H 212477 32 826 343 ltac:(vm_compute;auto))) as V.
  pose proof (Z.div_mod (word st 212477) 2 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (word st 212477) 2 ltac:(lia)) as B0.
  assert (R:bitSlice (word st 212477) 1 32 = word st 212477/2).
  { rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_small. change (0 <= word st 212477/2 < 2^31). lia. }
  split.
  - unfold even;lia.
  - pose proof (join_value d st 31 1 _ (RV.lit 1 0) _ 0 ltac:(lia) ltac:(lia) X eq_refl) as J.
    change (ev d st jr = value 32 (parts (bitSlice (word st 212477) 1 32) 0 31 1)) in J.
    unfold parts in J. rewrite (Z.mod_small _ _ U),Z.mod_0_l,Z.lor_0_r,Z.shiftl_mul_pow2,R in J by lia. exact J.
Qed.
Definition tail :=
  let j := (111 =? LoadHistory.opcode x) && F 215170 in
  if 103 =? LoadHistory.key x then F 215360 || j else j.
Lemma jump_lanes : G (node 5204) (dest st x tail).
Proof.
  pose proof (get _ _ H 104617 32 105 115 ltac:(vm_compute;auto)) as P.
  pose proof (LoadLogic.mux _ _ H 901 481 919 32 215170 (node 227995) (node 104617) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 215170 478 199 ltac:(vm_compute;auto))
    (get _ _ H 227995 32 468 5 ltac:(vm_compute;auto)) P) as U.
  pose proof (LoadLogic.mux _ _ H 1667 483 62 32 211242 (node 901) (node 104617) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (SeqDecode.jal d st H) U P) as J.
  pose proof (LoadLogic.mux _ _ H 4419 827 5 32 215360 jr (node 1667) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 215360 826 740 ltac:(vm_compute;auto)) indirect J) as R.
  pose proof (LoadLogic.mux _ _ H 5204 827 149 32 209793 (node 4419) (node 1667) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (decode_eq _ _ H 209793 198 158 103 ltac:(vm_compute;reflexivity) ltac:(lia)) R J) as T.
  unfold hit in T. rewrite LoadHistory.canonical in T. fold x in T.
  unfold dest,jump,tail. destruct (103 =? LoadHistory.key x) eqn:E.
  - apply Z.eqb_eq in E. rewrite <- SeqFetch.key_low,<- E in T |- *.
    destruct (F 215360);exact T.
  - destruct (111 =? LoadHistory.opcode x),(F 215170);exact T.
Qed.
Lemma step k p n q nq v c t pt nt r pr nr u y previous :
  row_at cells p n = Some (assignment k 32 (VExprCond (node q) (node t) (node u))) ->
  row_at cells pt nt = Some (assignment t 32 (VExprCond (node c) (node r) (node u))) ->
  row_at cells pr nr = Some (assignment r 32 (VExprCond (node 215170) (node 227995) (node u))) ->
  row_at cells 198 nq = Some (eqn q (test (RV.lit 32 v) code_expr)) ->
  0<=v<2^32 -> v<>103 -> B c y -> G (node u) (dest st x previous) ->
  G (node k) (dest st x (extend_bit (v =? LoadHistory.key x) y (F 215170) previous)).
Proof.
  intros K T R Q V D C U.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ R ltac:(lia)
    (tap_bit _ _ H 215170 478 199 ltac:(vm_compute;auto))
    (get _ _ H 227995 32 468 5 ltac:(vm_compute;auto)) U) as M.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ T ltac:(lia) C M U) as L.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ K ltac:(lia)
    (decode_eq _ _ H _ _ _ _ Q V) L U) as A.
  unfold hit in A. rewrite LoadHistory.canonical in A. fold x in A.
  unfold extend_bit. destruct (v =? LoadHistory.key x) eqn:E;[|exact A].
  destruct y,(F 215170);try exact A.
  assert (J:(103 =? LoadHistory.key x) = false) by (apply Z.eqb_neq;apply Z.eqb_eq in E;congruence).
  unfold dest,jump. rewrite J. exact A.
Qed.
Lemma branches : G (node 7214) (dest st x (decision st x)).
Proof.
  destruct (predicates d st H) as (C0&C1&C2&C3&C4&C5).
  pose proof jump_lanes as X5204.
  pose proof (step 6136 827 567 209777 157 99 215265 6033 827 430 5971 827 291 5204 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(discriminate) C0 X5204) as X6136.
  pose proof (step 6364 827 877 209772 156 4195 215250 6260 827 774 6199 827 671 6136 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(discriminate) C1 X6136) as X6364.
  pose proof (step 6591 828 148 209769 155 16483 215240 6488 828 44 6427 827 984 6364 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(discriminate) C2 X6364) as X6591.
  pose proof (step 6820 828 460 209754 154 20579 215230 6717 828 355 6654 828 251 6591 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(discriminate) C3 X6591) as X6820.
  pose proof (step 7048 828 790 209749 153 24675 215185 6944 828 679 6881 828 570 6820 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(discriminate) C4 X6820) as X7048.
  pose proof (step 7214 829 882 209744 152 28771 215053 7141 829 308 7094 828 899 7048 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(lia) ltac:(discriminate) C5 X7048) as X7214.
  rewrite <- (priority st x). exact X7214.
Qed.
Definition target (i:Z) :=
  if 0x30200073 =? i then word st 74219 else
  if 0x10200073 =? i then word st 73425 else jump st i.
Lemma chosen :
  PhysicalGuard.active st -> word st 208728 = 0 -> word st 99521 = 0 ->
  SeqTotal.redirect st x = true -> word st 74271 = target x.
Proof.
  intros A I N T.
  destruct (get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D X].
  pose proof (SeqDecode.match32 _ _ H 209472 198 120 0x30200073 (node 209152) _
    ltac:(vm_compute;reflexivity) X ltac:(lia) D) as M.
  pose proof (SeqDecode.match32 _ _ H 209487 198 121 0x10200073 (node 209152) _
    ltac:(vm_compute;reflexivity) X ltac:(lia) D) as S.
  pose proof (LoadLogic.mux _ _ H 73461 830 871 32 209487 (node 73425) (node 7214) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) S
    (get _ _ H 73425 32 830 391 ltac:(vm_compute;auto)) branches) as U.
  pose proof (LoadLogic.mux _ _ H 74271 831 428 32 209472 (node 74219) (node 73461) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) M
    (get _ _ H 74219 32 831 152 ltac:(vm_compute;auto)) U) as Y.
  pose proof (UValue.pin_value _ _ H 74271 831 428 _ ltac:(vm_compute;auto) (proj2 Y)) as Z0.
  unfold x in T. rewrite <- (SeqTotal.resolve _ _ H A I N) in T. fold x in Z0,T.
  unfold SeqBranches.redirect in T. unfold target.
  destruct (0x30200073 =? x),(0x10200073 =? x);try exact Z0.
  unfold dest in Z0. now rewrite T in Z0.
Qed.
End Run.
End NpcNextMux.
