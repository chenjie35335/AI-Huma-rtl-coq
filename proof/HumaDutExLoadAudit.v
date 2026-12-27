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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadBits
  HumaDutExLoadObserver HumaDutExLoadSteps HumaDutExLoadOrder.
Module ExLoadAudit.
Import ExLoadMask ExLoadTree ExLoadSteps.
Inductive action := Clear (complement:link) | Write (data:payload).
Record operation := Op { selector:mark; act:action }.
Definition merge (m x y:RV.expr) := ExLoadBits.either
  (ExLoadBits.both m x) (ExLoadBits.both (ExLoadBits.invert m) y).
Definition valid x e p :=
  let m := op (wide (selector p)) in
  ExLoadMask.wired (selector p) /\
  match act p with
  | Clear c => drives c 13312 (ExLoadBits.invert (RV.resize 13312 m)) /\
      drives (fresh x) 13312 (ExLoadBits.both e (op c))
  | Write b => ExLoadTree.valid b /\
      drives (fresh x) 13312 (merge m (ArbBus.expr (vector b)) e)
  end.
Fixpoint audit xs ps :=
  match xs,ps with
  | [],[] => True
  | x::xt,p::pt => valid x (fallback xt) p /\ audit xt pt
  | _,_ => False end.
Definition h (i:nat) := ExLoadObserver.history
  (nth i ExLoadObserver.paths (ltac:(let h := eval cbv [ExLoadObserver.paths] in ExLoadObserver.paths in
    lazymatch h with ?x::_ => exact x end))).
Definition operations := [
  Op (Mark (t (L 220598 123 587) 8 0) (L 177044 129 41) (L 177045 130 475) (L 177046 130 476) (L 177047 132 740) (L 177048 134 50) (L 177049 156 946))
    (Clear (L 231898 160 29));
  Op (Mark (t (L 220593 120 260) 8 0) (L 177036 123 585) (L 177037 129 31) (L 177038 129 32) (L 177039 130 474) (L 177040 132 739) (L 177041 134 49))
    (Clear (L 231896 156 945));
  Op (Mark (t (L 220589 117 561) 8 0) (L 177029 120 258) (L 177030 123 575) (L 177031 123 576) (L 177032 129 30) (L 177033 130 473) (L 177034 132 738))
    (Clear (L 231894 134 48));
  Op (Mark (t (L 220585 113 106) 8 0) (L 177021 117 559) (L 177022 120 248) (L 177023 120 249) (L 177024 123 574) (L 177025 129 29) (L 177026 130 472))
    (Clear (L 231892 132 737));
  Op (Mark (t (L 220580 107 150) 8 0) (L 177013 113 104) (L 177014 117 549) (L 177015 117 550) (L 177016 120 247) (L 177017 123 573) (L 177019 129 28))
    (Clear (L 231890 130 471));
  Op (Mark (t (L 220576 102 746) 8 0) (L 177006 107 148) (L 177007 113 94) (L 177008 113 95) (L 177009 117 548) (L 177010 120 246) (L 177011 123 572))
    (Clear (L 231888 129 27));
  Op (Mark (t (L 220571 67 427) 8 0) (L 176998 102 744) (L 176999 107 138) (L 177000 107 139) (L 177002 113 93) (L 177003 117 547) (L 177004 120 245))
    (Clear (L 231886 123 571));
  Op (Mark (t (L 220567 42 137) 8 0) (L 176991 94 939) (L 176992 104 714) (L 176993 104 715) (L 176994 108 99) (L 176995 114 786) (L 176996 118 392))
    (Clear (L 231884 121 376));
  Op (Mark (direct (L 282507 502 505) 7) (L 176982 503 30) (L 176984 503 820) (L 176985 503 821) (L 176986 504 565) (L 176987 505 486) (L 176988 508 475))
    (Write (Payload (h 0) (L 176952 838 288) (L 176957 837 615)));
  Op (Mark (direct (L 282531 502 520) 7) (L 176975 503 169) (L 176976 503 863) (L 176977 503 864) (L 176978 504 607) (L 176979 505 491) (L 176980 508 479))
    (Write (Payload (h 1) (L 176933 838 287) (L 176938 837 614)));
  Op (Mark (direct (L 282557 502 535) 7) (L 176967 503 308) (L 176968 504 22) (L 176969 504 23) (L 176970 504 649) (L 176971 505 496) (L 176972 508 483))
    (Write (Payload (h 2) (L 176913 838 286) (L 176918 837 613)));
  Op (Mark (direct (L 282583 502 550) 7) (L 176960 503 447) (L 176961 504 194) (L 176962 504 195) (L 176963 504 691) (L 176964 505 537) (L 176965 508 523))
    (Write (Payload (h 3) (L 176896 838 285) (L 176901 837 612)))].
Lemma checked : audit ExLoadOrder.stages operations.
Proof.
  do 8 (split; [vm_compute; repeat constructor;discriminate|]).
  do 4 (split; [split; [vm_compute;repeat constructor;discriminate|];
    split; [intro a;destruct a;vm_compute;repeat constructor;discriminate|vm_compute;reflexivity]|]).
  exact I.
Qed.
End ExLoadAudit.
