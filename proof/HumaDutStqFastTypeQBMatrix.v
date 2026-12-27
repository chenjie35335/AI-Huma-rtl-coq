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
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQLink HumaDutNpcNextGates HumaDutNpcNextExpect
 HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb
 HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutStqFastTypeQRank
 HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutStqFastTypeQOpLink.
From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
From Huma Require Import HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQPins.
From Huma Require Import HumaDutStqFastTypeQIdCert HumaDutStqFastTypeQHit HumaDutStqFastTypeQReverse.
From Huma Require Import HumaDutStqFastTypeQOwners HumaDutRobDoneDispatch.
Module StqFastTypeQBMatrix.
Import StqUpdate StqFastTypeQIdCert StqFastTypeQPins.
Definition slot i:=nth i [(Pin 220567 42 137);(Pin 220571 67 427);(Pin 220576 102 746);(Pin 220580 107 150);(Pin 220585 113 106);(Pin 220589 117 561);(Pin 220593 120 260);(Pin 220598 123 587)] (Pin 0 0 0).
Definition funct i:=nth i [(Pin 235511 848 870);(Pin 235546 848 905);(Pin 235581 848 940);(Pin 235616 848 975);(Pin 235651 848 1010);(Pin 235686 848 1045);(Pin 235721 848 1080);(Pin 235756 848 1115)] (Pin 0 0 0).
Definition gen i:=nth i [(Pin 220568 94 940);(Pin 220573 102 745);(Pin 220577 107 149);(Pin 220581 113 105);(Pin 220586 117 560);(Pin 220590 120 259);(Pin 220595 123 586);(Pin 220599 129 42)] (Pin 0 0 0).
Definition low i:=nth i [(Pin 220352 130 465);(Pin 220380 160 41);(Pin 220409 160 44);(Pin 220438 160 47);(Pin 220467 160 50);(Pin 220494 160 53);(Pin 220523 160 56);(Pin 220552 160 59)] (Pin 0 0 0).
Definition masked_pins:=[[(Pin 224827 444 50);(Pin 224829 456 909);(Pin 224831 459 90);(Pin 224833 459 150);(Pin 224835 459 210);(Pin 224837 459 270);(Pin 224840 460 43);(Pin 224842 460 104)];
[(Pin 224870 444 52);(Pin 224871 456 911);(Pin 224873 459 92);(Pin 224875 459 152);(Pin 224877 459 212);(Pin 224879 459 272);(Pin 224881 460 45);(Pin 224883 460 107)];
[(Pin 224911 444 54);(Pin 224913 456 913);(Pin 224915 459 94);(Pin 224917 459 154);(Pin 224919 459 214);(Pin 224921 459 274);(Pin 224923 460 47);(Pin 224925 460 110)];
[(Pin 224953 444 56);(Pin 224954 456 915);(Pin 224956 459 96);(Pin 224959 459 156);(Pin 224961 459 216);(Pin 224963 459 276);(Pin 224965 460 49);(Pin 224967 460 113)];
[(Pin 224995 444 58);(Pin 224996 456 917);(Pin 224998 459 98);(Pin 225000 459 158);(Pin 225002 459 218);(Pin 225004 459 278);(Pin 225007 460 51);(Pin 225009 460 116)];
[(Pin 225037 444 60);(Pin 225038 456 919);(Pin 225040 459 100);(Pin 225042 459 160);(Pin 225044 459 220);(Pin 225046 459 280);(Pin 225048 460 53);(Pin 225050 460 119)];
[(Pin 225079 444 62);(Pin 225081 456 921);(Pin 225083 459 102);(Pin 225085 459 162);(Pin 225087 459 222);(Pin 225089 459 282);(Pin 225091 460 55);(Pin 225093 460 122)];
[(Pin 225121 444 64);(Pin 225122 456 923);(Pin 225124 459 104);(Pin 225127 459 164);(Pin 225129 459 224);(Pin 225131 459 284);(Pin 225133 460 57);(Pin 225135 460 125)]].
Definition masked j i:=nth i (nth j masked_pins []) nilp.
Definition accum_pins:=[[(Pin 224827 444 50);(Pin 224830 458 399);(Pin 224832 463 380);(Pin 224834 465 248);(Pin 224836 468 36);(Pin 224839 471 90);(Pin 224841 473 347);(Pin 224843 475 315)];
[(Pin 224870 444 52);(Pin 224872 458 401);(Pin 224874 463 382);(Pin 224876 465 250);(Pin 224878 468 38);(Pin 224880 471 92);(Pin 224882 473 349);(Pin 224884 475 317)];
[(Pin 224911 444 54);(Pin 224914 458 403);(Pin 224916 463 384);(Pin 224918 465 252);(Pin 224920 468 40);(Pin 224922 471 94);(Pin 224924 473 351);(Pin 224926 475 319)];
[(Pin 224953 444 56);(Pin 224955 458 405);(Pin 224957 463 386);(Pin 224960 465 254);(Pin 224962 468 42);(Pin 224964 471 96);(Pin 224966 473 353);(Pin 224968 475 321)];
[(Pin 224995 444 58);(Pin 224997 458 407);(Pin 224999 463 388);(Pin 225001 465 256);(Pin 225003 468 44);(Pin 225006 471 98);(Pin 225008 473 355);(Pin 225010 475 323)];
[(Pin 225037 444 60);(Pin 225039 458 409);(Pin 225041 463 390);(Pin 225043 465 258);(Pin 225045 468 46);(Pin 225047 471 100);(Pin 225049 473 357);(Pin 225051 475 325)];
[(Pin 225079 444 62);(Pin 225082 458 411);(Pin 225084 463 392);(Pin 225086 465 260);(Pin 225088 468 48);(Pin 225090 471 102);(Pin 225092 473 359);(Pin 225094 475 327)];
[(Pin 225121 444 64);(Pin 225123 458 413);(Pin 225125 463 394);(Pin 225128 465 262);(Pin 225130 468 50);(Pin 225132 471 104);(Pin 225134 473 361);(Pin 225136 475 329)]].
Definition accum j i:=nth i (nth j accum_pins []) nilp.
Definition source i:=nth i [(Pin 219857 23 704);(Pin 219898 23 705);(Pin 219939 23 706);(Pin 219980 23 707);(Pin 220020 23 708);(Pin 220061 23 709);(Pin 220102 23 710);(Pin 220143 23 711)] nilp.
Definition stage i:=nth i [(Pin 235500 848 859);(Pin 235535 848 894);(Pin 235570 848 929);(Pin 235605 848 964);(Pin 235640 848 999);(Pin 235675 848 1034);(Pin 235710 848 1069);(Pin 235745 848 1104)] nilp.
Definition encode i:=ref (source i).
Definition gate j i:=StqFastTypeQOwners.owner j i.
Definition fill j i:=let x:=ref (gate j i) in let y:=join 2 1 x x in
 let z:=join 4 2 y y in let k:=join 8 4 z z in let l:=join 16 8 k k in join 32 16 l l.
Definition mask j i:=VExprBinOp VBinBAnd (encode i) (fill j i).
Definition merge j i:=VExprBinOp VBinBOr (ref (accum j i)) (ref (masked j (S i))).
Lemma inputs_ok i : (i<8)%nat -> at_pin (source i) 32 /\ at_pin (stage i) 32 /\
 drives (source i) 32 (VExprBinOp VBinBAnd (ref (stage i)) (node 35029)).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Local Notation memo:=(WbRobMask.cache [444;456;458;459;460;463;465;468;471;473;475]%nat).
Definition ok (f:WbRobMask.lookup_fn) p e:=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k w false None x) => (k =? id p) && (w =? 32) && StqFastTypeQIdCert.same x (RV.resize 32 e)
 | _ => false end.
Definition tested f j:=forallb (fun i=>ok f (masked j i) (mask j i)) (seq 0 8) &&
 forallb (fun i=>ok f (accum j (S i)) (merge j i)) (seq 0 7).
Lemma all : (let f:=memo in forallb (tested f) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma test p e : ok memo p e =true -> drives p 32 e.
Proof.
 unfold ok. rewrite WbRobMask.cache_ok. unfold drives.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (StqFastTypeQIdCert.sound _ _ X).
Qed.
Lemma links j : (j<8)%nat ->
 accum j 0=masked j 0 /\ accum j 7=data_pin j /\
 (forall i,(i<8)%nat -> drives (masked j i) 32 (mask j i)) /\
 (forall i,(i<7)%nat -> drives (accum j (S i)) 32 (merge j i)).
Proof.
 intro J. pose proof all as C. cbv zeta in C. apply forallb_forall with (x:=j) in C;[|apply in_seq;lia].
 unfold tested in C. apply andb_true_iff in C as [A B].
 assert (D:accum j 0=masked j 0 /\ accum j 7=data_pin j).
 { do 8 (destruct j;[split;reflexivity|]);lia. }
 refine (conj (proj1 D) (conj (proj2 D) _)). split;intros i I;apply test.
 - apply forallb_forall with (x:=i) in A;[exact A|apply in_seq;lia].
 - apply forallb_forall with (x:=i) in B;[exact B|apply in_seq;lia].
Qed.
End StqFastTypeQBMatrix.
