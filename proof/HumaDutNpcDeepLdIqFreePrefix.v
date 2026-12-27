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
From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeScMask HumaDutStqFastTypeScEncoder
 HumaDutStqFastTypeScPrefix HumaDutStqFastTypeScGrow HumaDutStqFastTypeScShift.
From Huma Require Import HumaDutNpcDeepLdIqFreeMask HumaDutNpcDeepLdIqFreeEncode HumaDutStqFastTypeQValid.
From Huma Require Import HumaDutResultCheck HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdIqEmpty HumaDutNpcDeepLdIqStock.
Module NpcDeepLdIqFreePrefix.
Import NpcDeepLdIqEmpty NpcDeepLdIqStock.
Import StqFastTypeScPrefix StqFastTypeScGrow ExLoadBits NpcDeepLdIqFreeMask.
Definition pre i:=nth i [(L 157646 119 192);(L 157725 162 375);(L 157806 246 125);(L 157886 277 151);(L 157966 306 561);(L 158047 348 604);(L 158129 378 86);(L 158211 403 376)] (L 0 0 0).
Definition start_pin i:=nth i [(L 157641 57 160);(L 157718 131 63);(L 157798 193 311);(L 157880 266 198);(L 157959 287 157);(L 158041 325 548);(L 158123 357 395);(L 158204 384 1221)] (L 0 0 0).
Definition neg i:=nth i [(L 157647 122 166);(L 157726 167 98);(L 157807 247 390);(L 157888 278 713);(L 157967 309 331);(L 158049 352 422);(L 158130 380 263);(L 158212 406 666)] (L 0 0 0).
Definition gone i:=nth i [(L 157717 129 808);(L 157797 191 90);(L 157879 251 363);(L 157958 286 97);(L 158040 323 283);(L 158122 356 383);(L 158203 383 807)] (L 0 0 0).
Definition tables:=[[(L 157642 96 78);(L 157643 105 288);(L 157644 109 1080);(L 157645 115 103);(L 157646 119 192)];
[(L 157719 133 546);(L 157721 156 300);(L 157722 157 286);(L 157723 160 392);(L 157724 161 444);(L 157725 162 375)];
[(L 157799 196 29);(L 157800 197 68);(L 157801 198 167);(L 157802 217 171);(L 157805 221 691);(L 157806 246 125)];
[(L 157881 267 739);(L 157882 268 162);(L 157883 268 536);(L 157884 269 653);(L 157885 270 486);(L 157886 277 151)];
[(L 157961 288 257);(L 157962 295 263);(L 157963 296 582);(L 157964 298 1114);(L 157965 302 890);(L 157966 306 561)];
[(L 158042 330 112);(L 158043 335 182);(L 158044 339 664);(L 158045 343 500);(L 158046 346 544);(L 158047 348 604)];
[(L 158124 358 385);(L 158125 359 147);(L 158126 360 146);(L 158127 360 578);(L 158128 365 186);(L 158129 378 86)];
[(L 158205 387 245);(L 158207 389 128);(L 158208 391 723);(L 158209 393 142);(L 158210 399 237);(L 158211 403 376)]].
Definition used:=[57;96;105;109;115;119;131;133;156;157;160;161;162;193;196;197;198;217;221;246;266;267;268;269;270;277;287;288;295;296;298;302;306;325;330;335;339;343;346;348;357;358;359;360;365;378;384;387;389;391;393;399;403]%nat.
Definition table j:=nth j tables [].
Definition source j:=match j with O=>ArbBus.expr empty|S _=>op (start_pin j) end.
Definition request st j:=match j with O=>pool st|S _=>word st (id (start_pin j)) end.
Definition width0 j:=match j with O=>2|S _=>1 end.
Lemma facts j : (j<8)%nat ->
 atwidth (pre j) 64 /\
 drives (neg j) 64 (invert (RV.resize 64 (up (pre j) 64 1))) /\
 drives (selection j) 64 (both (source j) (op (neg j))).
Proof. intro J. do 8 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition bitmap:=map (fun n=>existsb (Nat.eqb n) used) (seq 0 804).
Fixpoint testrow f w l xs last:= match xs with
 | []=> (w=?64) && (id l=?id last)
 | k::ys=> (0<?w) && (w<?64) && NpcBankCheck.drive f k 64 (stage l 64 w) &&
    testrow f (w+w) k ys last end.
Lemma checked : let f:=ResultCheck.cache bitmap in
 forallb (fun j=>NpcBankCheck.widthb f (start_pin j) 64 &&
    testrow f (width0 j) (start_pin j) (table j) (pre j)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma run xs w l last x: testrow (ResultCheck.cache bitmap) w l xs last=true ->
 atwidth l 64 -> span x w (word st (id l)) -> span x 64 (word st (id last)).
Proof.
 revert w l. induction xs as [|k ys IH];intros w l T W A;cbn [testrow] in T.
 - rewrite andb_true_iff,!Z.eqb_eq in T. destruct T as [U V]. now rewrite U,V in A.
 - destruct (andb_prop _ _ T) as [Z0 R]. destruct (andb_prop _ _ Z0) as [V D].
   rewrite andb_true_iff,!Z.ltb_lt in V. apply NpcBankCheck.drive_ok in D.
   exact (IH (w+w) k R (width_of _ _ _ D) (expand _ _ H _ _ _ _ _ W V ltac:(lia) D A)).
Qed.
Lemma prefix j : (j<8)%nat -> span (request st j) 64 (word st (id (pre j))).
Proof.
 intro J. destruct (andb_prop _ _ (proj1 (forallb_forall _ _) checked j ltac:(apply in_seq;lia))) as [W T].
 apply (run (table j) (width0 j) (start_pin j) (pre j) (request st j) T (NpcBankCheck.width_ok _ _ _ W)). destruct j;[exact (seed _ _ H)|apply base].
Qed.
Lemma raw_value j : (j<8)%nat -> models d st 64 (source j) (test (request st j mod 2^64)).
Proof.
 intro J.
 assert (Y:atwidth (start_pin j) 64) by (do 8 (destruct j;[vm_compute;auto|]);lia).
 pose proof (PhysicalPc.get _ _ H _ _ _ _ Y) as V.
 destruct j;[exact (NpcDeepLdIqStock.raw _ _ H)|]. cbn [request]. rewrite (Z.mod_small _ _ (proj1 V)). exact (from_good d st 64 (op (start_pin (S j))) _ V).
Qed.
Lemma picked j i : (j<8)%nat -> 0<=i<64 ->
 chosen j st i = Z.testbit (single (request st j) (word st (id (pre j)))) i.
Proof.
 intros J I. destruct (facts j J) as [W [D M]].
 pose proof (rising d st H (pre j) 64 1 W ltac:(lia) ltac:(lia)) as U.
 pose proof (inverted d st _ _ _ (sized d st 64 _ _ ltac:(lia)
   (from_good d st _ _ _ U))) as A.
 pose proof (drive d st H (neg j) 64 _ _ ltac:(lia) D A) as B.
 pose proof (referenced d st H (neg j) 64 _ (width_of _ _ _ D) B) as C.
 pose proof (drive d st H (selection j) 64 _ _ ltac:(lia) M
   (conjunction d st _ _ _ _ _ (raw_value j J) C) i I) as F.
 unfold single. rewrite Z.mod_pow2_bits_low,Z.land_spec,Z.lnot_spec by lia. exact F.
Qed.
Lemma drop_wire j:(j<7)%nat ->
 drives (gone j) 64 (invert (RV.resize 64 (op (selection j)))) /\
 drives (start_pin (S j)) 64 (both (source j) (op (gone j))).
Proof. intro J. do 7 (destruct j;[vm_compute;repeat split|]);lia. Qed.
Lemma next j q:(j<7)%nat -> 0<=q<64 ->
 Z.testbit (request st (S j)) q=(Z.testbit (request st j) q && negb (chosen j st q)).
Proof.
 intros J Q. destruct (drop_wire _ J) as [N D].
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (shape j ltac:(lia))) as V.
 pose proof (inverted d st _ _ _ (sized d st 64 _ _ ltac:(lia) (from_good d st 64 (op (selection j)) _ V))) as A.
 pose proof (drive d st H (gone j) 64 _ _ ltac:(lia) N A) as B.
 pose proof (referenced d st H (gone j) 64 _ (width_of _ _ _ N) B) as C.
 pose proof (drive d st H (start_pin (S j)) 64 _ _ ltac:(lia) D
   (conjunction d st _ _ _ _ _ (raw_value j ltac:(lia)) C) q Q) as E.
 unfold test in E. rewrite Z.mod_pow2_bits_low in E by lia. exact E.
Qed.
Theorem scheduled j : (j<8)%nat -> Z.testbit (word st (id (pre j))) 63=true ->
 let x:=word st (id (encoder j)) in 0<=x<64 /\ Z.testbit (request st j) x=true /\ chosen j st x=true.
Proof.
 intros J R. destruct (earliest _ _ (prefix j J) R) as [x [X [W P]]].
 cbv zeta. rewrite (NpcDeepLdIqFreeEncode.encoded j J _ _ H x X (fun i I=>eq_trans (picked j i J I) (P i I))). split;[exact X|]. split;[exact W|]. rewrite (picked j x J X), (P x X). apply Z.eqb_refl.
Qed.
End Logic.
End NpcDeepLdIqFreePrefix.
