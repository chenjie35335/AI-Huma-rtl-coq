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
From Huma Require Import HumaDutStq. Import Stq. Module StqLanes.
Definition lane0 := Path
  (Pin 174735 250 246) (Pin 114542 306 472) (Pin 174736 309 291) (Pin 174737 251 92)
  (Pin 174738 316 55) (Pin 174739 251 93) (Pin 174740 266 55) (Pin 174742 322 753)
  (Pin 344916 251 106) (Pin 344915 251 105) (Pin 388261 11 1011) (Pin 344913 266 59).
Lemma lane0_ok : valid lane0.
Proof. vm_compute. repeat constructor. Qed.
Definition lane1 := Path
  (Pin 174777 250 263) (Pin 114557 329 483) (Pin 174778 334 229) (Pin 174779 251 121)
  (Pin 174780 339 325) (Pin 174781 251 122) (Pin 174784 266 68) (Pin 174785 343 161)
  (Pin 344300 251 135) (Pin 344299 251 134) (Pin 388030 11 780) (Pin 344298 266 72).
Lemma lane1_ok : valid lane1.
Proof. vm_compute. repeat constructor. Qed.
Definition lane2 := Path
  (Pin 174820 250 280) (Pin 114574 343 160) (Pin 174821 346 172) (Pin 174822 251 150)
  (Pin 174823 348 263) (Pin 174824 251 151) (Pin 174825 266 81) (Pin 174826 352 217)
  (Pin 343667 251 164) (Pin 343666 251 163) (Pin 387689 11 439) (Pin 343665 266 85).
Lemma lane2_ok : valid lane2.
Proof. vm_compute. repeat constructor. Qed.
Definition lane3 := Path
  (Pin 174859 250 297) (Pin 114593 352 216) (Pin 174860 355 357) (Pin 174861 251 179)
  (Pin 174863 356 179) (Pin 174864 251 180) (Pin 174865 266 94) (Pin 174866 357 320)
  (Pin 343025 251 193) (Pin 343024 251 192) (Pin 387422 11 172) (Pin 343023 266 98).
Lemma lane3_ok : valid lane3.
Proof. vm_compute. repeat constructor. Qed.
Definition lane4 := Path
  (Pin 174901 250 314) (Pin 114616 357 319) (Pin 174902 358 213) (Pin 174903 251 208)
  (Pin 174904 359 106) (Pin 174905 251 209) (Pin 174906 266 107) (Pin 174907 360 106)
  (Pin 342366 251 222) (Pin 342365 251 221) (Pin 387066 10 1980) (Pin 342364 266 111).
Lemma lane4_ok : valid lane4.
Proof. vm_compute. repeat constructor. Qed.
Definition lane5 := Path
  (Pin 174938 250 331) (Pin 114642 360 105) (Pin 174939 360 537) (Pin 174940 251 237)
  (Pin 174941 365 138) (Pin 174942 251 238) (Pin 174943 266 120) (Pin 174944 378 39)
  (Pin 341702 251 251) (Pin 341701 251 250) (Pin 386824 10 1738) (Pin 341700 266 124).
Lemma lane5_ok : valid lane5.
Proof. vm_compute. repeat constructor. Qed.
Definition lane6 := Path
  (Pin 174974 250 348) (Pin 114669 378 38) (Pin 174976 380 224) (Pin 174977 251 266)
  (Pin 174978 381 599) (Pin 174979 251 267) (Pin 174980 266 133) (Pin 174981 383 768)
  (Pin 341035 251 280) (Pin 341034 251 279) (Pin 386504 10 1418) (Pin 341033 266 137).
Lemma lane6_ok : valid lane6.
Proof. vm_compute. repeat constructor. Qed.
Definition lane7 := Path
  (Pin 175014 250 365) (Pin 114723 383 767) (Pin 175016 384 296) (Pin 175017 251 295)
  (Pin 175018 386 278) (Pin 175019 251 296) (Pin 175020 266 146) (Pin 175021 388 385)
  (Pin 333958 251 309) (Pin 333954 251 308) (Pin 383067 9 203) (Pin 333945 266 150).
Lemma lane7_ok : valid lane7.
Proof. vm_compute. repeat constructor. Qed.
Definition paths := [lane0;lane1;lane2;lane3;lane4;lane5;lane6;lane7].
Definition get i := nth i paths lane0.
Lemma checked i : (i < 8)%nat -> valid (get i).
Proof.
  destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];intro N;
    [exact lane0_ok|exact lane1_ok|exact lane2_ok|exact lane3_ok|
     exact lane4_ok|exact lane5_ok|exact lane6_ok|exact lane7_ok|lia].
Qed.
Definition matches st i :=
  let t := get i in
  prior st i st_en st_en_in = Z.b2z (enable st t) /\
  prior st i st_width st_width_in = HumaStore.width (sizecode st t) /\
  prior st i st_addr st_addr_in = addr st t /\
  prior st i st_data st_data_in = data st t.
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i < 8)%nat -> matches (fst (snapshots j)) i.
Proof.
  intros L N. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  pose proof (enabled _ _ H _ (checked i N)) as E.
  pose proof (width_path _ _ H U _ (checked i N)) as W.
  destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;
    exact (conj E (conj W (conj eq_refl eq_refl))).
Qed.
End StqLanes.
Print Assumptions StqLanes.on_trace.
