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
Module PclenRead.
Definition ports := [
  Port (L 130326 218 369) (L 130333 222 277) (L 130313 222 276) (L 130322 247 163) (L 130324 250 241) 362768 464;
  Port (L 130407 218 770) (L 130415 225 20) (L 130393 225 19) (L 130394 247 186) (L 130401 250 258) 362776 472;
  Port (L 130545 219 154) (L 130552 228 20) (L 130526 228 19) (L 130535 247 209) (L 130542 250 275) 362784 480;
  Port (L 130727 219 559) (L 130728 231 20) (L 130703 231 19) (L 130713 247 232) (L 130721 250 292) 362792 488;
  Port (L 130807 219 966) (L 130808 234 20) (L 130803 234 19) (L 130804 247 255) (L 130805 250 309) 362800 496;
  Port (L 130936 220 389) (L 130940 237 20) (L 130919 237 19) (L 130925 247 278) (L 130930 250 326) 362808 504;
  Port (L 131109 220 800) (L 131117 240 20) (L 131077 240 19) (L 131083 247 301) (L 131092 250 343) 362816 512;
  Port (L 131215 221 237) (L 131218 243 20) (L 131201 243 19) (L 131204 247 324) (L 131208 250 360) 362824 520].
Definition at_slot i := nth i ports (hd (Port (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) 0 0) ports).
Definition last i := L (Npc.rvc i) 251 (89+29*i).
Definition extract line idx := VExprBinOp VBinShr line (VExprBinOp VBinMul idx (RV.num 1)).
Definition certified i := proper 6 (tag i 6) /\ proper 3 (FetchLine.off i) /\
  wired i 6 8 (StqPack.expr array) (at_slot i) /\
  drives (last i) 1 (extract (op (result (at_slot i))) (tap_expr 3 (FetchLine.off i))).
Lemma cert i : (i<8)%nat -> certified i.
Proof. intro I. do 8 (destruct i; [vm_compute; repeat constructor; discriminate|]);lia. Qed.
Local Opaque array.
Definition lane_bit z i := Z.shiftr z i mod 2^1.
Lemma shift_bit d st line idx z i :
  good d st 8 line z -> good d st 3 idx i ->
  ev d st (RV.resize 1 (extract line idx)) = value 1 (lane_bit z i).
Proof.
  intros [B A] [I E]. unfold ev,RV.resize,RV.cast,extract in *. cbn [evalExpr sfbits]. rewrite A,E.
  change (Sret (HMapBits (szBAnd
    (szCastV (Build_SZ 1 32 false)
      (Build_SZ (Z.shiftr (z mod 2^8) (((i mod 2^3)*1) mod 2^32)) 8 false))
    (Build_SZ (2^1-1) 1 false))) = value 1 (lane_bit z i)).
  rewrite (Z.mod_small _ _ B), (Z.mod_small _ _ I), Z.mul_1_r,(Z.mod_small i (2^32) ltac:(lia)),
    trunc by lia. rewrite mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Definition row st q := word st (PclenBank.key q) mod 2^8.
Theorem read d st i : observed d st -> routed d st -> (i<8)%nat ->
  0<=ftq st i<64 /\ 0<=lane st i<8 /\
  word st (Npc.rvc i) = lane_bit (row st (ftq st i)) (lane st i).
Proof.
  intros H U I. destruct (cert _ I) as (T & J & W & D).
  pose proof (address d st H _ 6 (or_intror eq_refl) T) as A.
  pose proof (good_tap d st H 3 _ ltac:(lia) J) as B.
  change (0<=ftq st i<64) in A.
  split; [exact A|]. split; [exact (proj1 B)|].
  assert (Bound:0<=item st (ftq st i)<2^8) by (apply Z.mod_pos_bound;lia).
  pose proof (access d st H i 6 8 (StqPack.expr array) (at_slot i) (item st (ftq st i))
    (or_intror eq_refl) ltac:(lia) T W U Bound
    (fun Q => array_shift d st H _ _ A Q)) as E.
  pose proof (compute _ _ H _ _ _ _ _ _ D (shift_bit _ _ _ _ _ _ E B)) as R.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in R.
  rewrite selected in R by exact A. cbn [id last] in R. unfold word at 1. rewrite R. reflexivity.
Qed.
End PclenRead.
