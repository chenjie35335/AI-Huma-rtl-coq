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
From Huma Require Import HumaDutArbBus HumaDutArbKill HumaDutArbVectors.
Import ArbKill.
Module ArbSources.
Definition requests := [
  Request (L 95664 302 867) (Tap 282506 1 None 503 819) (Tap 282508 32 None 502 506)
    (L 34955 306 538) (L 34956 504 564) (L 34957 503 31) (L 34958 503 822) (L 34959 504 566) (L 34960 505 487) (L 34961 508 476);
  Request (L 95621 302 866) (Tap 282530 1 None 503 862) (Tap 282532 32 None 502 521)
    (L 34946 306 537) (L 34947 504 606) (L 34948 503 170) (L 34949 503 865) (L 34950 504 608) (L 34951 505 492) (L 34952 508 480);
  Request (L 95580 302 865) (Tap 282555 1 None 504 21) (Tap 282558 32 None 502 536)
    (L 34938 306 536) (L 34939 504 648) (L 34940 503 309) (L 34941 504 24) (L 34942 504 650) (L 34943 505 497) (L 34944 508 484);
  Request (L 95536 302 864) (Tap 282582 1 None 504 193) (Tap 282584 32 None 502 551)
    (L 34930 306 535) (L 34931 504 690) (L 34932 503 448) (L 34933 504 196) (L 34934 504 692) (L 34935 505 538) (L 34936 508 524);
  Request (L 53452 380 9) (Tap 53237 193 (Some 145) 378 16) (Tap 53237 193 (Some 113) 378 16)
    (L 34921 381 434) (L 34922 383 728) (L 34923 380 7) (L 34924 381 433) (L 34925 383 727) (L 34926 384 195) (L 34927 386 178);
  Request (L 53448 379 191) (Tap 53232 193 (Some 145) 378 5) (Tap 53232 193 (Some 113) 378 5)
    (L 34913 381 303) (L 34914 383 725) (L 34915 379 189) (L 34916 381 302) (L 34917 383 724) (L 34918 384 193) (L 34919 386 177);
  Request (L 53445 381 170) (Tap 53226 193 (Some 145) 379 187) (Tap 53226 193 (Some 113) 379 187)
    (L 34905 383 594) (L 34906 384 191) (L 34907 381 168) (L 34908 383 593) (L 34909 384 190) (L 34910 386 175) (L 34911 388 230);
  Request (L 53441 381 35) (Tap 53218 193 (Some 145) 379 186) (Tap 53218 193 (Some 113) 379 186)
    (L 34896 383 463) (L 34897 384 188) (L 34898 381 33) (L 34899 383 462) (L 34900 384 187) (L 34901 386 173) (L 34902 388 229);
  Request (L 53438 380 778) (Tap 53210 193 (Some 145) 379 185) (Tap 53210 193 (Some 113) 379 185)
    (L 34888 383 332) (L 34889 384 185) (L 34890 380 776) (L 34891 383 331) (L 34892 384 184) (L 34893 386 171) (L 34894 388 228);
  Request (L 53434 382 260) (Tap 53201 193 (Some 145) 380 774) (Tap 53201 193 (Some 113) 380 774)
    (L 34880 383 1026) (L 34881 385 177) (L 34882 382 258) (L 34883 383 1025) (L 34884 385 176) (L 34885 387 501) (L 34886 390 40)].
Definition port r := Tap (id (pulse r)) 1 None (page (pulse r)) (idx (pulse r)).
Definition linked c r :=
  certified r /\ ArbBus.field ArbVectors.permissions (pos c) 1 = Some (Some (port r)).
Definition idle c := ArbBus.field ArbVectors.tags ((17-pos c)*7) 7 = Some None.
Definition used := skipn 8 ports.
Definition unused := firstn 8 ports.
Lemma links : Forall2 linked used requests.
Proof. do 10 (apply Forall2_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Lemma tied : Forall idle unused.
Proof. do 8 (apply Forall_cons;[vm_compute;reflexivity|]);constructor. Qed.
Lemma request d st c r : observed d st -> linked c r ->
  (ArbVectors.permit st c =? 1) = (flag st PhysicalGuard.running && keep st r).
Proof.
  intros H [C W]. unfold ArbVectors.permit,ArbVectors.fetch. rewrite W.
  destruct (flag st PhysicalGuard.running);[|reflexivity].
  change ((word st (id (pulse r)) =? 1) = keep st r).
  exact (ArbKill.permit _ _ H _ C).
Qed.
End ArbSources.
