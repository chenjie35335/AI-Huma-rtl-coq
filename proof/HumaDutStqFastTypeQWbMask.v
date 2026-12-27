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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeScMask HumaDutStqFastTypeScCert HumaDutStqFastTypeScEncoder HumaDutGprPermitPins.
Module StqFastTypeQWbMask.
Import StqFastTypeScMask StqFastTypeScCert.
Definition selection i:=nth i [(ReadZero.L 94870 157 210);(ReadZero.L 94947 198 93);(ReadZero.L 95026 268 516)] (ReadZero.L 0 0 0).
Definition encoder i:=nth i [(ReadZero.L 94937 399 222);(ReadZero.L 95015 433 637);(ReadZero.L 95094 458 367)] (ReadZero.L 0 0 0).
Definition bottom i:=nth i [(ReadZero.L 94872 160 316);(ReadZero.L 94949 217 133);(ReadZero.L 95028 269 635)] (ReadZero.L 0 0 0).
Definition chains:=[[(ReadZero.L 94873 161 435);(ReadZero.L 94874 162 364);(ReadZero.L 94875 167 86);(ReadZero.L 94876 190 99);(ReadZero.L 94877 191 77);(ReadZero.L 94878 193 299);(ReadZero.L 94879 196 19);(ReadZero.L 94880 197 58);(ReadZero.L 94881 198 92);(ReadZero.L 94882 217 132);(ReadZero.L 94883 221 653);(ReadZero.L 94884 246 87);(ReadZero.L 94885 247 354);(ReadZero.L 94886 250 386);(ReadZero.L 94888 251 332);(ReadZero.L 94889 266 167);(ReadZero.L 94890 267 710);(ReadZero.L 94891 268 136);(ReadZero.L 94892 268 514);(ReadZero.L 94893 269 633);(ReadZero.L 94894 270 463);(ReadZero.L 94895 277 132);(ReadZero.L 94896 278 695);(ReadZero.L 94897 279 552);(ReadZero.L 94898 286 75);(ReadZero.L 94899 287 140);(ReadZero.L 94900 288 240);(ReadZero.L 94901 295 246);(ReadZero.L 94902 296 565);(ReadZero.L 94904 298 1098);(ReadZero.L 94905 302 874);(ReadZero.L 94906 306 545);(ReadZero.L 94907 309 315);(ReadZero.L 94908 318 420);(ReadZero.L 94909 323 266);(ReadZero.L 94910 325 531);(ReadZero.L 94911 330 95);(ReadZero.L 94912 335 165);(ReadZero.L 94913 339 647);(ReadZero.L 94914 343 483);(ReadZero.L 94915 346 495);(ReadZero.L 94916 348 585);(ReadZero.L 94917 352 403);(ReadZero.L 94918 355 543);(ReadZero.L 94920 356 365);(ReadZero.L 94921 357 377);(ReadZero.L 94922 358 367);(ReadZero.L 94923 359 130);(ReadZero.L 94924 360 129);(ReadZero.L 94925 360 561);(ReadZero.L 94926 365 162);(ReadZero.L 94927 378 62);(ReadZero.L 94928 380 248);(ReadZero.L 94929 381 623);(ReadZero.L 94930 383 791);(ReadZero.L 94931 384 1205);(ReadZero.L 94932 387 230);(ReadZero.L 94933 389 113);(ReadZero.L 94934 391 708);(ReadZero.L 94936 393 126);(ReadZero.L 94937 399 222)];
[(ReadZero.L 94950 221 654);(ReadZero.L 94951 246 88);(ReadZero.L 94952 247 355);(ReadZero.L 94953 250 387);(ReadZero.L 94954 251 333);(ReadZero.L 94955 266 168);(ReadZero.L 94956 267 711);(ReadZero.L 94957 268 137);(ReadZero.L 94958 268 515);(ReadZero.L 94959 269 634);(ReadZero.L 94960 270 464);(ReadZero.L 94961 277 133);(ReadZero.L 94963 278 696);(ReadZero.L 94964 279 553);(ReadZero.L 94965 286 76);(ReadZero.L 94966 287 141);(ReadZero.L 94967 288 241);(ReadZero.L 94969 295 247);(ReadZero.L 94970 296 566);(ReadZero.L 94971 298 1099);(ReadZero.L 94972 302 875);(ReadZero.L 94973 306 546);(ReadZero.L 94974 309 316);(ReadZero.L 94975 318 421);(ReadZero.L 94976 323 267);(ReadZero.L 94977 325 532);(ReadZero.L 94978 330 96);(ReadZero.L 94980 335 166);(ReadZero.L 94981 339 648);(ReadZero.L 94982 343 484);(ReadZero.L 94983 346 496);(ReadZero.L 94984 348 586);(ReadZero.L 94985 352 404);(ReadZero.L 94986 355 544);(ReadZero.L 94987 356 366);(ReadZero.L 94988 357 378);(ReadZero.L 94989 358 368);(ReadZero.L 94990 359 131);(ReadZero.L 94991 360 130);(ReadZero.L 94992 360 562);(ReadZero.L 94993 365 163);(ReadZero.L 94994 378 63);(ReadZero.L 94996 380 249);(ReadZero.L 94997 381 624);(ReadZero.L 94998 383 792);(ReadZero.L 94999 384 1206);(ReadZero.L 95000 387 231);(ReadZero.L 95001 389 114);(ReadZero.L 95002 391 709);(ReadZero.L 95003 393 127);(ReadZero.L 95004 399 223);(ReadZero.L 95005 403 362);(ReadZero.L 95006 406 652);(ReadZero.L 95007 413 1);(ReadZero.L 95008 415 854);(ReadZero.L 95009 417 188);(ReadZero.L 95010 419 79);(ReadZero.L 95012 424 4);(ReadZero.L 95013 427 705);(ReadZero.L 95014 431 440);(ReadZero.L 95015 433 637)];
[(ReadZero.L 95029 270 465);(ReadZero.L 95030 277 134);(ReadZero.L 95031 278 697);(ReadZero.L 95032 279 554);(ReadZero.L 95033 286 77);(ReadZero.L 95034 287 142);(ReadZero.L 95035 288 242);(ReadZero.L 95036 295 248);(ReadZero.L 95037 296 567);(ReadZero.L 95039 298 1100);(ReadZero.L 95040 302 876);(ReadZero.L 95041 306 547);(ReadZero.L 95042 309 317);(ReadZero.L 95043 318 422);(ReadZero.L 95044 323 268);(ReadZero.L 95045 325 533);(ReadZero.L 95046 330 97);(ReadZero.L 95047 335 167);(ReadZero.L 95048 339 649);(ReadZero.L 95049 343 485);(ReadZero.L 95050 346 497);(ReadZero.L 95051 348 587);(ReadZero.L 95052 352 405);(ReadZero.L 95053 355 545);(ReadZero.L 95055 356 367);(ReadZero.L 95056 357 379);(ReadZero.L 95057 358 369);(ReadZero.L 95058 359 132);(ReadZero.L 95059 360 131);(ReadZero.L 95060 360 563);(ReadZero.L 95061 365 164);(ReadZero.L 95062 378 64);(ReadZero.L 95063 380 250);(ReadZero.L 95064 381 625);(ReadZero.L 95065 383 793);(ReadZero.L 95066 384 1207);(ReadZero.L 95067 387 232);(ReadZero.L 95068 389 115);(ReadZero.L 95069 391 710);(ReadZero.L 95072 393 128);(ReadZero.L 95073 399 224);(ReadZero.L 95074 403 363);(ReadZero.L 95075 406 653);(ReadZero.L 95076 413 2);(ReadZero.L 95077 415 855);(ReadZero.L 95078 417 189);(ReadZero.L 95079 419 80);(ReadZero.L 95080 424 5);(ReadZero.L 95081 427 706);(ReadZero.L 95082 431 441);(ReadZero.L 95083 433 638);(ReadZero.L 95084 436 935);(ReadZero.L 95085 440 574);(ReadZero.L 95086 444 1);(ReadZero.L 95088 447 403);(ReadZero.L 95089 451 193);(ReadZero.L 95090 451 920);(ReadZero.L 95091 453 0);(ReadZero.L 95092 455 263);(ReadZero.L 95093 456 865);(ReadZero.L 95094 458 367)]].
Definition ports j:=combine (nth j chains []) (map snd StqFastTypeScCert.ports).
Lemma shape j : (j<3)%nat -> atwidth (selection j) 64.
Proof. intro J. do 3 (destruct j;[vm_compute;auto|]);lia. Qed.
Section Port.
Variable j:nat.
Hypothesis J:(j<3)%nat.
Local Notation selected := (selection j).
Fixpoint expr p i := match p with
 | Zero w=>RV.lit w 0 | Probe=>tap_expr 1 (t selected 64 i)
 | Join u v=>join (width u+width v) (width v) (expr u i) (expr v i) end.
Definition chosen st i := Z.testbit (word st (id selected)) i.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma read i p : valid p -> 0<=i<64 ->
 good d st (width p) (expr p i) (num p (chosen st i)).
Proof.
 induction p as [n| |a A b B];cbn [valid width expr num];intros V I.
 - split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity].
 - pose proof (RobFlags.bit_at d st H (t selected 64 i)
      ltac:(split;[exact (shape _ J)|cbn [t offset size];lia])) as F.
   change (ev d st (tap_expr 1 (t selected 64 i))=value 1
     (Z.b2z (bitSlice (word st (id selected)) i (i+1)=?1))) in F.
   rewrite Reclaim.extract in F by lia. split;[destruct (chosen _ _);cbn;lia|exact F].
 - destruct V as (P & Q & R & S). exact (LoadAddress.combine _ _ _ _ _ _ _ _ R S (A P I) (B Q I)).
Qed.
Definition mask st i := if chosen st i then i else 0.
Lemma piece i p : certified i p -> 0<=i<64 ->
 good d st 6 (expr p i) (mask st i).
Proof.
 intros (V & W & X & Y) I. pose proof (read i p V I) as R. rewrite W in R.
 unfold mask. destruct (chosen st i);[now rewrite X in R|now rewrite Y in R].
Qed.
End Circuit.
Fixpoint ok i l ps :=
 match ps with
 | [] => i=64 /\ id l=id (encoder j)
 | (r,p)::ts=>i<64 /\ certified i p /\ drives r 6 (VExprBinOp VBinBOr (op l) (expr p i)) /\ ok (i+1) r ts
 end.
Fixpoint verify i l ps :=
 match ps with
 | [] => (i=?64) && (id l=?id (encoder j))
 | (r,p)::ts=>(i<?64) && legal p && (width p=?6) && (num p true=?i) && (num p false=?0) &&
    GprPermitFast.drives_b (row_at cells) r 6 (VExprBinOp VBinBOr (op l) (expr p i)) && verify (i+1) r ts
 end.
Lemma extract i l ps : verify i l ps=true -> ok i l ps.
Proof.
 revert i l. induction ps as [|[r p] ps IH];intros i l;cbn [verify ok].
 - rewrite andb_true_iff,!Z.eqb_eq;auto.
 - rewrite !andb_true_iff,Z.ltb_lt,!Z.eqb_eq. intros [[[[[[A B] C] D] E] F] G].
   exact (conj A (conj (conj (sound _ B) (conj C (conj D E)))
    (conj (GprPermitFast.drives_ok _ _ _ _ F) (IH _ _ G)))).
Qed.
End Port.
Lemma cert j : (j<3)%nat -> ok j 3 (bottom j) (ports j).
Proof. intro J. apply extract. do 3 (destruct j;[vm_compute;reflexivity|]);lia. Qed.
End StqFastTypeQWbMask.
