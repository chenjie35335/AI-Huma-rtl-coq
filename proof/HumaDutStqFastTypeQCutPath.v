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


From Huma Require Import HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutRobDoneDispatch.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutSqNextWbPins HumaDutStqArray HumaDutStqRead HumaDutSqWbd HumaDutReadTree.



From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity.
From Huma Require Import HumaDutNpcNextPacket HumaDutNpcDeepLaunch HumaDutNpcDeepRelay
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextDispatch.

From Huma Require Import HumaDutRobDoneStep HumaDutRobDoneOrigin HumaDutRobDoneSpan
 HumaDutRobDoneOccupancy HumaDutSqPrefix.
From Huma Require Import HumaDutWbRobIngress.

From Huma Require Import HumaStore HumaDutSqGates.
From Huma Require Import HumaDutRobDoneSurvival.




From Huma Require Import HumaDutRobDoneGrant.
From Huma Require Import HumaDutIrqWindow.






From Huma Require Import HumaDutRobDoneRoom.
From Huma Require Import HumaDutStqFastTypeQCutRotate.
From Huma Require Import HumaDutArbKill HumaDutGprPermitPins.
Module StqFastTypeQCutPath.
Import WbRobMask StqFastTypeQCutRotate.
Definition route:=[((ReadZero.L 280266 501 387),(ReadZero.L 117307 502 61),(ReadZero.L 117308 502 711));
((ReadZero.L 280258 501 386),(ReadZero.L 117309 502 60),(ReadZero.L 117310 502 710));
((ReadZero.L 280250 501 385),(ReadZero.L 117311 502 59),(ReadZero.L 117312 502 709));
((ReadZero.L 280242 501 384),(ReadZero.L 117313 502 58),(ReadZero.L 117314 502 708));
((ReadZero.L 280233 501 383),(ReadZero.L 117315 502 57),(ReadZero.L 117317 502 707));
((ReadZero.L 280223 501 382),(ReadZero.L 117318 502 56),(ReadZero.L 117319 502 706));
((ReadZero.L 280215 501 381),(ReadZero.L 117320 502 55),(ReadZero.L 117321 502 705));
((ReadZero.L 280205 501 380),(ReadZero.L 117322 502 54),(ReadZero.L 117323 502 704));
((ReadZero.L 280196 501 379),(ReadZero.L 117324 502 53),(ReadZero.L 117325 502 703));
((ReadZero.L 280187 501 378),(ReadZero.L 117326 502 52),(ReadZero.L 117327 502 702));
((ReadZero.L 280177 501 377),(ReadZero.L 117328 502 51),(ReadZero.L 117329 502 701));
((ReadZero.L 280169 501 376),(ReadZero.L 117331 502 50),(ReadZero.L 117332 502 700));
((ReadZero.L 280160 501 375),(ReadZero.L 117333 502 49),(ReadZero.L 117334 502 699));
((ReadZero.L 280151 501 374),(ReadZero.L 117335 502 48),(ReadZero.L 117336 502 698));
((ReadZero.L 280143 501 373),(ReadZero.L 117337 502 47),(ReadZero.L 117338 502 697));
((ReadZero.L 280133 501 372),(ReadZero.L 117339 502 46),(ReadZero.L 117340 502 696));
((ReadZero.L 280125 501 371),(ReadZero.L 117341 502 45),(ReadZero.L 117342 502 695));
((ReadZero.L 280117 501 370),(ReadZero.L 117343 502 44),(ReadZero.L 117344 502 694));
((ReadZero.L 280107 501 369),(ReadZero.L 117345 502 43),(ReadZero.L 117346 502 693));
((ReadZero.L 280099 501 368),(ReadZero.L 117347 502 42),(ReadZero.L 117348 502 692));
((ReadZero.L 280090 501 367),(ReadZero.L 117349 502 41),(ReadZero.L 117350 502 691));
((ReadZero.L 280080 501 366),(ReadZero.L 117352 502 40),(ReadZero.L 117353 502 690));
((ReadZero.L 280071 501 365),(ReadZero.L 117354 502 39),(ReadZero.L 117355 502 689));
((ReadZero.L 280063 501 364),(ReadZero.L 117356 502 38),(ReadZero.L 117357 502 688));
((ReadZero.L 280054 501 363),(ReadZero.L 117358 502 37),(ReadZero.L 117360 502 687));
((ReadZero.L 280044 501 362),(ReadZero.L 117361 502 36),(ReadZero.L 117362 502 686));
((ReadZero.L 280035 501 361),(ReadZero.L 117363 502 35),(ReadZero.L 117364 502 685));
((ReadZero.L 280027 501 360),(ReadZero.L 117365 502 34),(ReadZero.L 117366 502 684));
((ReadZero.L 280019 501 359),(ReadZero.L 117368 502 33),(ReadZero.L 117369 502 683));
((ReadZero.L 280010 501 358),(ReadZero.L 117370 502 32),(ReadZero.L 117371 502 682));
((ReadZero.L 279999 501 357),(ReadZero.L 117372 502 31),(ReadZero.L 117373 502 681));
((ReadZero.L 279991 501 356),(ReadZero.L 117375 502 30),(ReadZero.L 117376 502 680));
((ReadZero.L 279983 501 355),(ReadZero.L 117377 502 29),(ReadZero.L 117378 502 679));
((ReadZero.L 279973 501 354),(ReadZero.L 117379 502 28),(ReadZero.L 117380 502 678));
((ReadZero.L 279964 501 353),(ReadZero.L 117381 502 27),(ReadZero.L 117383 502 677));
((ReadZero.L 279956 501 352),(ReadZero.L 117384 502 26),(ReadZero.L 117385 502 676));
((ReadZero.L 279947 501 351),(ReadZero.L 117386 502 25),(ReadZero.L 117387 502 675));
((ReadZero.L 279937 501 350),(ReadZero.L 117388 502 24),(ReadZero.L 117389 502 674));
((ReadZero.L 279928 501 349),(ReadZero.L 117391 502 23),(ReadZero.L 117392 502 673));
((ReadZero.L 279920 501 348),(ReadZero.L 117393 502 22),(ReadZero.L 117394 502 672));
((ReadZero.L 279911 501 347),(ReadZero.L 117395 502 21),(ReadZero.L 117396 502 671));
((ReadZero.L 279902 501 346),(ReadZero.L 117398 502 20),(ReadZero.L 117399 502 670));
((ReadZero.L 279893 501 345),(ReadZero.L 117400 502 19),(ReadZero.L 117401 502 669));
((ReadZero.L 279885 501 344),(ReadZero.L 117402 502 18),(ReadZero.L 117403 502 668));
((ReadZero.L 279877 501 343),(ReadZero.L 117404 502 17),(ReadZero.L 117406 502 667));
((ReadZero.L 279869 501 342),(ReadZero.L 117407 502 16),(ReadZero.L 117408 502 666));
((ReadZero.L 279861 501 341),(ReadZero.L 117409 502 15),(ReadZero.L 117410 502 665));
((ReadZero.L 279853 501 340),(ReadZero.L 117411 502 14),(ReadZero.L 117412 502 664));
((ReadZero.L 279844 501 339),(ReadZero.L 117414 502 13),(ReadZero.L 117415 502 663));
((ReadZero.L 279835 501 338),(ReadZero.L 117416 502 12),(ReadZero.L 117417 502 662));
((ReadZero.L 279826 501 337),(ReadZero.L 117418 502 11),(ReadZero.L 117419 502 661));
((ReadZero.L 279817 501 336),(ReadZero.L 117421 502 10),(ReadZero.L 117422 502 660));
((ReadZero.L 279809 501 335),(ReadZero.L 117423 502 9),(ReadZero.L 117424 502 659));
((ReadZero.L 279801 501 334),(ReadZero.L 117425 502 8),(ReadZero.L 117426 502 658));
((ReadZero.L 279792 501 333),(ReadZero.L 117427 502 7),(ReadZero.L 117429 502 657));
((ReadZero.L 279784 501 332),(ReadZero.L 117430 502 6),(ReadZero.L 117431 502 656));
((ReadZero.L 279776 501 331),(ReadZero.L 117432 502 5),(ReadZero.L 117433 502 655));
((ReadZero.L 279767 501 330),(ReadZero.L 117434 502 4),(ReadZero.L 117435 502 654));
((ReadZero.L 279758 501 329),(ReadZero.L 117437 502 3),(ReadZero.L 117438 502 653));
((ReadZero.L 279749 501 328),(ReadZero.L 117439 502 2),(ReadZero.L 117440 502 652));
((ReadZero.L 279740 501 327),(ReadZero.L 117441 502 1),(ReadZero.L 117442 502 651));
((ReadZero.L 279731 501 326),(ReadZero.L 117444 502 0),(ReadZero.L 117445 502 650));
((ReadZero.L 279723 501 325),(ReadZero.L 117446 501 873),(ReadZero.L 117447 502 649));
((ReadZero.L 279714 501 324),(ReadZero.L 117448 501 872),(ReadZero.L 117449 502 648))].
Definition row i:=nth i route (hd (ReadZero.L 0 0 0,ReadZero.L 0 0 0,ReadZero.L 0 0 0) route).
Definition payload i:=fst (fst (row i)).
Definition mask i:=snd (fst (row i)).
Definition signal i:=snd (row i).
Definition expr i:=VExprBinOp VBinBAnd (ReadZero.op (payload i)) (node 165934).
Definition drives_b (f:lookup_fn) l w e :=
  match f (ReadZero.page l) (ReadZero.idx l) with
  | Some (RV.Eqn j u false None x) => (j =? ReadZero.id l) && (u =? w) && StqFastTypeQIdCert.same x (RV.resize w e)
  | _ => false end.
Lemma drives_ok f l w e : drives_b f l w e=true -> eqn_at f l w e.
Proof.
  unfold drives_b,eqn_at. destruct (f _ _) as [[j u [] [a|] x]|];try discriminate.
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (StqFastTypeQIdCert.sound _ _ X).
Qed.
Definition test f i:= GprPermitFast.shape_b f (payload i) 32 &&
 drives_b f (mask i) 32 (expr i) &&
 drives_b f (signal i) 1 (VExprUniOp VUniOr (ReadZero.op (mask i))) &&
 match ArbBus.field bank (Z.of_nat i) 1 with
 | Some (Some t)=> match offset t with None=> key t=?ReadZero.id (signal i) | _=>false end
 | _=>false end.
Lemma checked : forallb (test (cache [501;502]%nat)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma path i : (i<64)%nat ->
 ReadZero.atwidth (payload i) 32 /\ ReadZero.drives (mask i) 32 (expr i) /\
 ReadZero.drives (signal i) 1 (VExprUniOp VUniOr (ReadZero.op (mask i))) /\
 exists t, ArbBus.field bank (Z.of_nat i) 1=Some (Some t) /\ offset t=None /\ key t=ReadZero.id (signal i).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 64 0 i) ltac:(lia))) as C.
 unfold test in C. rewrite !andb_true_iff in C.
 destruct C as [[[A E] F] G].
 apply GprPermitFast.shape_ok in A. apply drives_ok in E,F.
 unfold shape,eqn_at in A,E,F. rewrite cache_ok in A,E,F.
 refine (conj A (conj E (conj F _))).
 destruct (ArbBus.field _ _ _) as [[t|]|] eqn:T;try discriminate.
 destruct (offset t) eqn:R;try discriminate. exists t. apply Z.eqb_eq in G. auto.
Qed.
Theorem conflict d st i : observed d st -> (i<64)%nat ->
 Z.testbit (ArbBus.val st bank) (Z.of_nat i)=negb (Z.land (word st (ReadZero.id (payload i))) (word st 165934)=?0).
Proof.
 intros H I. destruct (path i I) as (A&B&C&t&R&O&K).
 pose proof (ArbBus.slice d st bank (Z.of_nat i) 1 _ H valid ltac:(lia) ltac:(lia) ltac:(rewrite width;lia) R) as U.
 rewrite <- Reclaim.extract by lia. unfold ArbBus.read,pick,StqWrite.cut in U.
 rewrite O,K in U. rewrite U.
 exact (ReadRoute.bit_value d st _ _ (ArbKill.conflict d st H
   (Tap (ReadZero.id (payload i)) 32 None (ReadZero.page (payload i)) (ReadZero.idx (payload i))) _ _ (conj A eq_refl) B C)).
Qed.
End StqFastTypeQCutPath.
