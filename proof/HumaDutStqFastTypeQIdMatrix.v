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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry
 HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields
 HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.

From Huma Require Import HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQOwners HumaDutRobDoneDispatch.
Module StqFastTypeQIdMatrix.
Import StqUpdate StqFastTypeQIdCert StqFastTypeQPins.
Definition slot i:=nth i [(Pin 220567 42 137);(Pin 220571 67 427);(Pin 220576 102 746);(Pin 220580 107 150);(Pin 220585 113 106);(Pin 220589 117 561);(Pin 220593 120 260);(Pin 220598 123 587)] (Pin 0 0 0).
Definition funct i:=nth i [(Pin 235511 848 870);(Pin 235546 848 905);(Pin 235581 848 940);(Pin 235616 848 975);(Pin 235651 848 1010);(Pin 235686 848 1045);(Pin 235721 848 1080);(Pin 235756 848 1115)] (Pin 0 0 0).
Definition gen i:=nth i [(Pin 220568 94 940);(Pin 220573 102 745);(Pin 220577 107 149);(Pin 220581 113 105);(Pin 220586 117 560);(Pin 220590 120 259);(Pin 220595 123 586);(Pin 220599 129 42)] (Pin 0 0 0).
Definition low i:=nth i [(Pin 220352 130 465);(Pin 220380 160 41);(Pin 220409 160 44);(Pin 220438 160 47);(Pin 220467 160 50);(Pin 220494 160 53);(Pin 220523 160 56);(Pin 220552 160 59)] (Pin 0 0 0).
Definition masked_pins:=[[(Pin 224844 444 51);(Pin 224845 456 910);(Pin 224847 459 91);(Pin 224849 459 151);(Pin 224851 459 211);(Pin 224854 459 271);(Pin 224856 460 44);(Pin 224858 460 105)];
[(Pin 224886 444 53);(Pin 224887 456 912);(Pin 224889 459 93);(Pin 224891 459 153);(Pin 224893 459 213);(Pin 224895 459 273);(Pin 224897 460 46);(Pin 224899 460 108)];
[(Pin 224928 444 55);(Pin 224929 456 914);(Pin 224931 459 95);(Pin 224933 459 155);(Pin 224935 459 215);(Pin 224937 459 275);(Pin 224939 460 48);(Pin 224941 460 111)];
[(Pin 224969 444 57);(Pin 224970 456 916);(Pin 224972 459 97);(Pin 224975 459 157);(Pin 224977 459 217);(Pin 224979 459 277);(Pin 224981 460 50);(Pin 224983 460 114)];
[(Pin 225011 444 59);(Pin 225012 456 918);(Pin 225014 459 99);(Pin 225016 459 159);(Pin 225018 459 219);(Pin 225021 459 279);(Pin 225023 460 52);(Pin 225025 460 117)];
[(Pin 225053 444 61);(Pin 225054 456 920);(Pin 225056 459 101);(Pin 225059 459 161);(Pin 225061 459 221);(Pin 225063 459 281);(Pin 225065 460 54);(Pin 225067 460 120)];
[(Pin 225096 444 63);(Pin 225097 456 922);(Pin 225099 459 103);(Pin 225101 459 163);(Pin 225103 459 223);(Pin 225105 459 283);(Pin 225107 460 56);(Pin 225109 460 123)];
[(Pin 225138 444 65);(Pin 225139 456 924);(Pin 225141 459 105);(Pin 225144 459 165);(Pin 225146 459 225);(Pin 225148 459 285);(Pin 225150 460 58);(Pin 225152 460 126)]].
Definition masked j i:=nth i (nth j masked_pins []) nilp.
Definition accum_pins:=[[(Pin 224844 444 51);(Pin 224846 458 400);(Pin 224848 463 381);(Pin 224850 465 249);(Pin 224852 468 37);(Pin 224855 471 91);(Pin 224857 473 348);(Pin 224859 475 316)];
[(Pin 224886 444 53);(Pin 224888 458 402);(Pin 224890 463 383);(Pin 224892 465 251);(Pin 224894 468 39);(Pin 224896 471 93);(Pin 224898 473 350);(Pin 224901 475 318)];
[(Pin 224928 444 55);(Pin 224930 458 404);(Pin 224932 463 385);(Pin 224934 465 253);(Pin 224936 468 41);(Pin 224938 471 95);(Pin 224940 473 352);(Pin 224942 475 320)];
[(Pin 224969 444 57);(Pin 224971 458 406);(Pin 224974 463 387);(Pin 224976 465 255);(Pin 224978 468 43);(Pin 224980 471 97);(Pin 224982 473 354);(Pin 224984 475 322)];
[(Pin 225011 444 59);(Pin 225013 458 408);(Pin 225015 463 389);(Pin 225017 465 257);(Pin 225019 468 45);(Pin 225022 471 99);(Pin 225024 473 356);(Pin 225026 475 324)];
[(Pin 225053 444 61);(Pin 225055 458 410);(Pin 225058 463 391);(Pin 225060 465 259);(Pin 225062 468 47);(Pin 225064 471 101);(Pin 225066 473 358);(Pin 225069 475 326)];
[(Pin 225096 444 63);(Pin 225098 458 412);(Pin 225100 463 393);(Pin 225102 465 261);(Pin 225104 468 49);(Pin 225106 471 103);(Pin 225108 473 360);(Pin 225110 475 328)];
[(Pin 225138 444 65);(Pin 225140 458 414);(Pin 225143 463 395);(Pin 225145 465 263);(Pin 225147 468 51);(Pin 225149 471 105);(Pin 225151 473 362);(Pin 225153 475 330)]].
Definition accum j i:=nth i (nth j accum_pins []) nilp.
Definition encode i:=join 12 2 (join 10 3 (slice (slot i) 8 0 7) (ref (funct i))) (join 2 1 (ref (gen i)) (ref (low i))).
Definition gate j i:=StqFastTypeQOwners.owner j i.
Definition fill j i:=let x:=ref (gate j i) in let y:=join 2 1 x x in
 let z:=join 4 2 y y in join 12 8 z (join 8 4 z z).
Definition mask j i:=VExprBinOp VBinBAnd (encode i) (fill j i).
Definition merge j i:=VExprBinOp VBinBOr (ref (accum j i)) (ref (masked j (S i))).
Definition pins i:=at_pin (slot i) 8 /\ at_pin (funct i) 3 /\ at_pin (gen i) 1 /\ at_pin (low i) 1 /\
 id (slot i)=nth i RobDispatch.destination 0.
Lemma inputs_ok i : (i<8)%nat -> pins i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Local Notation memo:=(WbRobMask.cache [444;456;458;459;460;463;465;468;471;473;475]%nat).
Definition ok (f:WbRobMask.lookup_fn) p e:=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k w false None x) => (k =? id p) && (w =? 12) && StqFastTypeQIdCert.same x (RV.resize 12 e)
 | _ => false end.
Definition tested f j:=forallb (fun i=>ok f (masked j i) (mask j i)) (seq 0 8) &&
 forallb (fun i=>ok f (accum j (S i)) (merge j i)) (seq 0 7).
Lemma all : (let f:=memo in forallb (tested f) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma test p e : ok memo p e =true -> drives p 12 e.
Proof.
 unfold ok. rewrite WbRobMask.cache_ok. unfold drives.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (StqFastTypeQIdCert.sound _ _ X).
Qed.
Lemma links j : (j<8)%nat ->
 accum j 0=masked j 0 /\ accum j 7=tags j /\
 (forall i,(i<8)%nat -> drives (masked j i) 12 (mask j i)) /\
 (forall i,(i<7)%nat -> drives (accum j (S i)) 12 (merge j i)).
Proof.
 intro J. pose proof all as C. cbv zeta in C. apply forallb_forall with (x:=j) in C;[|apply in_seq;lia].
 unfold tested in C. apply andb_true_iff in C as [A B].
 assert (D:accum j 0=masked j 0 /\ accum j 7=tags j).
 { do 8 (destruct j;[split;reflexivity|]);lia. }
 refine (conj (proj1 D) (conj (proj2 D) _)). split;intros i I;apply test.
 - apply forallb_forall with (x:=i) in A;[exact A|apply in_seq;lia].
 - apply forallb_forall with (x:=i) in B;[exact B|apply in_seq;lia].
Qed.
End StqFastTypeQIdMatrix.
