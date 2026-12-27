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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqRead HumaDutStqArray
  HumaDutSqWbd HumaDutSqPrefix HumaDutExLoadRob HumaDutExLoadRetire.
Import Stq.
From Huma Require Import HumaDutMemReady.
Import MemReady.
Module MemReadyStore.
Definition pos i := (2*i)%nat.
Definition path i := StqTrace.lane i.
Definition ent i := entry (path i).
Definition vec := Tap 117591 128 (Some 0) 105 66.
Definition shift i := VExprBinOp VBinShr (tap_expr 64 vec)
  (VExprBinOp VBinMul (tap_expr 6 (StqRead.idx (StqTrace.bus i))) (RV.num 1)).
Definition live st q := Z.shiftr (pick st 64 vec mod 2^64) q mod 2^1 =? 1.
Record chain := Chain { alive:pin; va:pin; pa:pin; data:pin; wb:pin;
  npf:pin; faultfree:pin; nc:pin; fresh:pin; nd:pin; pending:pin;
  eqid:pin; tagged:pin; eqflag:pin }.
Definition net (i:nat) := nth i [
  Chain (Pin 174743 218 385) (Pin 174744 251 94) (Pin 174745 266 56) (Pin 174746 267 635) (Pin 174747 268 67) (Pin 174748 251 95) (Pin 174749 268 465) (Pin 174750 251 96) (Pin 174752 269 587) (Pin 174753 251 97) (Pin 174754 270 425) (Pin 174755 251 98) (Pin 174756 277 96) (Pin 174757 251 99);
  Chain (Pin 174786 218 786) (Pin 174787 251 123) (Pin 174788 266 69) (Pin 174789 267 643) (Pin 174790 268 74) (Pin 174791 251 124) (Pin 174792 268 469) (Pin 174794 251 125) (Pin 174795 269 591) (Pin 174796 251 126) (Pin 174797 270 428) (Pin 174798 251 127) (Pin 174799 277 99) (Pin 174800 251 128);
  Chain (Pin 174827 219 170) (Pin 174828 251 152) (Pin 174829 266 82) (Pin 174830 267 651) (Pin 174831 268 81) (Pin 174832 251 153) (Pin 174833 268 473) (Pin 174834 251 154) (Pin 174835 269 595) (Pin 174836 251 155) (Pin 174837 270 431) (Pin 174838 251 156) (Pin 174839 277 102) (Pin 174840 251 157);
  Chain (Pin 174867 219 575) (Pin 174868 251 181) (Pin 174869 266 95) (Pin 174870 267 659) (Pin 174871 268 88) (Pin 174873 251 182) (Pin 174874 268 477) (Pin 174875 251 183) (Pin 174876 269 599) (Pin 174877 251 184) (Pin 174878 270 434) (Pin 174879 251 185) (Pin 174880 277 105) (Pin 174881 251 186);
  Chain (Pin 174908 219 982) (Pin 174909 251 210) (Pin 174910 266 108) (Pin 174911 267 667) (Pin 174912 268 95) (Pin 174913 251 211) (Pin 174914 268 481) (Pin 174915 251 212) (Pin 174916 269 603) (Pin 174917 251 213) (Pin 174918 270 437) (Pin 174919 251 214) (Pin 174920 277 108) (Pin 174921 251 215);
  Chain (Pin 174945 220 405) (Pin 174946 251 239) (Pin 174947 266 121) (Pin 174948 267 675) (Pin 174949 268 102) (Pin 174950 251 240) (Pin 174951 268 485) (Pin 174952 251 241) (Pin 174953 269 607) (Pin 174954 251 242) (Pin 174955 270 440) (Pin 174956 251 243) (Pin 174957 277 111) (Pin 174958 251 244);
  Chain (Pin 174982 220 816) (Pin 174983 251 268) (Pin 174985 266 134) (Pin 174986 267 683) (Pin 174987 268 109) (Pin 174988 251 269) (Pin 174989 268 489) (Pin 174990 251 270) (Pin 174991 269 611) (Pin 174992 251 271) (Pin 174993 270 443) (Pin 174994 251 272) (Pin 174996 277 114) (Pin 174997 251 273);
  Chain (Pin 175022 221 253) (Pin 175023 251 297) (Pin 175024 266 147) (Pin 175025 267 691) (Pin 175026 268 116) (Pin 175027 251 298) (Pin 175028 268 493) (Pin 175029 251 299) (Pin 175030 269 616) (Pin 175031 251 300) (Pin 175032 270 447) (Pin 175034 251 301) (Pin 175035 277 117) (Pin 175036 251 302)] (Chain (Pin 174743 218 385) (Pin 174744 251 94) (Pin 174745 266 56) (Pin 174746 267 635) (Pin 174747 268 67) (Pin 174748 251 95) (Pin 174749 268 465) (Pin 174750 251 96) (Pin 174752 269 587) (Pin 174753 251 97) (Pin 174754 270 425) (Pin 174755 251 98) (Pin 174756 277 96) (Pin 174757 251 99)).
Definition land k a b := drives k 1 (VExprBinOp VBinLAnd (ref a) b).
Definition tap i o := sl (ent i) o 1.
Definition inv k i o := drives k 1 (VExprUniOp VUniNot (tap i o)).
Definition cert i c :=
  at_pin (ent i) 166 /\
  drives (alive c) 1 (shift i) /\
  land (va c) (alive c) (tap i 165) /\
  land (pa c) (va c) (tap i 164) /\
  land (data c) (pa c) (tap i 163) /\
  land (wb c) (data c) (tap i 155) /\
  inv (npf c) i 162 /\ land (faultfree c) (wb c) (ref (npf c)) /\
  inv (nc c) i 154 /\ land (fresh c) (faultfree c) (ref (nc c)) /\
  inv (nd c) i 151 /\ land (pending c) (fresh c) (ref (nd c)) /\
  drives (eqid c) 1 (VExprBinOp VBinEq (sl (ent i) 38 7) (tap_expr 7 (sel (rob i) 147 27))) /\
  land (tagged c) (pending c) (ref (eqid c)) /\
  drives (eqflag c) 1 (VExprBinOp VBinEq (tap i 37) (tap_expr 1 (sel (rob i) 147 26))) /\
  land (pred (header_of (pos i))) (tagged c) (ref (eqflag c)).
Lemma checked i : (i<8)%nat -> cert i (net i).
Proof. do 8 (destruct i;[intros;vm_compute;repeat constructor;discriminate|]). lia. Qed.
Lemma enabled st i : (i<8)%nat ->
  word st (id (MemReady.valid (header_of (pos i))))=prior st i st_en st_en_in.
Proof. do 8 (destruct i;[intros;reflexivity|]). lia. Qed.
Import StqTrace.
Section Decode.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma selected i k : (i<8)%nat -> drives k 1 (shift i) ->
  B (id k) (live st (qid st i)).
Proof.
  intros N D.
  destruct (good_tap _ _ H 64 vec ltac:(lia) ltac:(split;[vm_compute;auto|cbn;lia])) as [_ A].
  destruct (good_tap _ _ H 6 _ ltac:(lia) (proj1 (StqTrace.cert i N))) as [Q L].
  fold (StqRead.index st (bus i)) in Q,L. fold (qid st i) in Q,L.
  apply (compute _ _ H _ _ _ _ _ _ D).
  unfold ev,RV.resize,RV.cast,shift in *. cbn [evalExpr sfbits]. rewrite A,L.
  set (q:=qid st i) in *.
  change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (pick st 64 vec mod 2^64)
      (((q mod 2^6)*1) mod 2^32) mod 2^1) 1 false) (Build_SZ (2^1-1) 1 false))) = value 1 (Z.b2z (live st q))).
  rewrite (Z.mod_small q _ Q),Z.mul_1_r,(Z.mod_small q (2^32) ltac:(lia)).
  unfold live. set (x:=Z.shiftr _ q mod 2^1).
  assert (0<=x<2) by (unfold x;apply Z.mod_pos_bound;lia).
  assert (x=0 \/ x=1) as [-> | ->] by lia;reflexivity.
Qed.
Definition ready_bits i :=
  let hit := flagbit st (path i) in
  let x := word st (id (ent i)) in
  live st (qid st i) && hit 165 && hit 164 && hit 163 && hit 155 &&
  negb (hit 162) && negb (hit 154) && negb (hit 151) &&
  (bitSlice x 38 (38+7) =? ExLoadRetire.robno st i) && (bitSlice x 37 (37+1) =? rob_flag st i).
Lemma check i : (i<8)%nat -> B (id (pred (header_of (pos i)))) (ready_bits i).
Proof.
  intro I. destruct (checked i I) as (T & A & V & P & D & W & X & J & Y & K & Z0 & U & E & M & F & N).
  pose proof (selected _ _ I A) as S.
  pose proof (Stq.field_bit _ _ H (path i)) as getbit.
  pose proof (MemReady.both _ _ H _ _ _ _ _ V S (getbit 165 T ltac:(lia))) as V0.
  pose proof (MemReady.both _ _ H _ _ _ _ _ P V0 (getbit 164 T ltac:(lia))) as P0.
  pose proof (MemReady.both _ _ H _ _ _ _ _ D P0 (getbit 163 T ltac:(lia))) as D0.
  pose proof (MemReady.both _ _ H _ _ _ _ _ W D0 (getbit 155 T ltac:(lia))) as W0.
  pose proof (Stq.neg _ _ H _ _ _ X (getbit 162 T ltac:(lia))) as X0.
  pose proof (Stq.neg _ _ H _ _ _ Y (getbit 154 T ltac:(lia))) as Y0.
  pose proof (Stq.neg _ _ H _ _ _ Z0 (getbit 151 T ltac:(lia))) as Z1.
  pose proof (MemReady.both _ _ H _ _ _ _ _ J W0 X0) as J0.
  pose proof (MemReady.both _ _ H _ _ _ _ _ K J0 Y0) as K0.
  pose proof (MemReady.both _ _ H _ _ _ _ _ U K0 Z1) as U0.
  destruct (rob_read _ _ H _ I) as [B1 B7].
  pose proof (MemReady.equal _ _ H _ _ _ _ _ _ E
    (MemReady.slice _ _ H _ _ 38 7 T ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) B7) as E0.
  pose proof (MemReady.equal _ _ H _ _ _ _ _ _ F
    (MemReady.slice _ _ H _ _ 37 1 T ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) B1) as F0.
  pose proof (MemReady.both _ _ H _ _ _ _ _ M U0 E0) as M0.
  exact (MemReady.both _ _ H _ _ _ _ _ N M0 F0).
Qed.
End Decode.
End MemReadyStore.
