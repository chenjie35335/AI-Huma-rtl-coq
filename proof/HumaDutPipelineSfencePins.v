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
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate.
From Huma Require Import HumaDutStqFastTypePins.

From Huma Require Import HumaDutNpcDeepVector.
From Huma Require Import HumaDutGprLastImmPins.
From Huma Require Import HumaDutCsrPathClass HumaDutCsrPathMark.
From Huma Require Import HumaDutPipelineSfenceVector.
Module PipelineSfencePins.
Import StqFastTypeTree StqFastTypeGate PipelineSfenceVector.
Record entry:=Pins {cmp:link;ff:link;inv:link;sys:link;cc:link;side:link;csr:link;seven:link;three:link;mid:link;rd:link;qual:link;sf:link;ce:link;e:link;cb:link;b:link;cm:link;m:link;cw:link;w:link;cs:link;sret:link}.
Definition pins i:=nth i [
 Pins (L 132832 394 16) (L 133111 394 38) (L 133128 400 65) (L 133133 403 427) (L 133122 400 64) (L 133100 400 62) (L 133359 403 426) (L 133173 394 44) (L 133178 394 45) (L 133181 400 67) (L 134803 394 75) (L 133184 403 429) (L 133464 407 20) (L 133135 394 39) (L 133393 407 14) (L 133140 394 40) (L 133411 407 15) (L 133144 394 41) (L 133431 407 16) (L 133154 394 42) (L 133447 407 17) (L 133168 394 43) (L 133449 407 18);
 Pins (L 135364 394 78) (L 135600 394 100) (L 135626 400 105) (L 135627 403 461) (L 135622 400 104) (L 135588 400 102) (L 135918 403 460) (L 135656 394 106) (L 135662 394 107) (L 135665 400 107) (L 137296 394 137) (L 135675 403 463) (L 135978 407 44) (L 135628 394 101) (L 135953 407 38) (L 135629 394 102) (L 135954 407 39) (L 135630 394 103) (L 135965 407 40) (L 135641 394 104) (L 135966 407 41) (L 135650 394 105) (L 135976 407 42);
 Pins (L 137906 394 140) (L 138085 394 162) (L 138114 401 35) (L 138117 403 495) (L 138105 401 34) (L 138074 401 32) (L 138423 403 494) (L 138190 394 168) (L 138193 394 169) (L 138194 401 37) (L 139824 394 199) (L 138205 403 497) (L 138471 407 68) (L 138127 394 163) (L 138441 407 62) (L 138145 394 164) (L 138454 407 63) (L 138159 394 165) (L 138459 407 64) (L 138170 394 166) (L 138466 407 65) (L 138181 394 167) (L 138469 407 66);
 Pins (L 140445 394 202) (L 140617 394 224) (L 140643 401 75) (L 140651 403 529) (L 140637 401 74) (L 140606 401 72) (L 140914 403 528) (L 140716 394 230) (L 140720 394 231) (L 140731 401 77) (L 142345 394 261) (L 140749 403 531) (L 140968 407 92) (L 140662 394 225) (L 140927 407 86) (L 140666 394 226) (L 140936 407 87) (L 140678 394 227) (L 140943 407 88) (L 140689 394 228) (L 140950 407 89) (L 140702 394 229) (L 140959 407 90);
 Pins (L 142942 394 264) (L 143133 394 286) (L 143184 401 115) (L 143194 403 563) (L 143165 401 114) (L 143123 401 112) (L 143422 403 562) (L 143276 394 292) (L 143283 394 293) (L 143284 401 117) (L 144893 394 323) (L 143287 403 565) (L 143504 407 116) (L 143214 394 287) (L 143457 407 110) (L 143222 394 288) (L 143468 407 111) (L 143228 394 289) (L 143477 407 112) (L 143244 394 290) (L 143480 407 113) (L 143260 394 291) (L 143492 407 114);
 Pins (L 145427 394 326) (L 145689 394 348) (L 145726 401 155) (L 145731 404 27) (L 145725 401 154) (L 145672 401 152) (L 145947 404 26) (L 145759 394 354) (L 145766 394 355) (L 145776 401 157) (L 147409 394 385) (L 145784 404 29) (L 146055 407 140) (L 145737 394 349) (L 145974 407 134) (L 145740 394 350) (L 145987 407 135) (L 145749 394 351) (L 146002 407 136) (L 145751 394 352) (L 146016 407 137) (L 145758 394 353) (L 146035 407 138);
 Pins (L 147958 394 388) (L 148197 394 410) (L 148228 401 195) (L 148229 404 61) (L 148213 401 194) (L 148194 401 192) (L 148507 404 60) (L 148252 394 416) (L 148256 394 417) (L 148259 401 197) (L 149903 394 447) (L 148269 404 63) (L 148581 407 164) (L 148238 394 411) (L 148531 407 158) (L 148241 394 412) (L 148546 407 159) (L 148244 394 413) (L 148563 407 160) (L 148245 394 414) (L 148570 407 161) (L 148246 394 415) (L 148574 407 162);
 Pins (L 150478 394 450) (L 150688 394 472) (L 150708 401 235) (L 150712 404 95) (L 150699 401 234) (L 150686 401 232) (L 151024 404 94) (L 150781 394 478) (L 150786 394 479) (L 150794 401 237) (L 152400 394 509) (L 150800 404 97) (L 151080 407 188) (L 150722 394 473) (L 151038 407 182) (L 150729 394 474) (L 151045 407 183) (L 150736 394 475) (L 151046 407 184) (L 150750 394 476) (L 151063 407 185) (L 150767 394 477) (L 151070 407 186)] (Pins (L 132832 394 16) (L 133111 394 38) (L 133128 400 65) (L 133133 403 427) (L 133122 400 64) (L 133100 400 62) (L 133359 403 426) (L 133173 394 44) (L 133178 394 45) (L 133181 400 67) (L 134803 394 75) (L 133184 403 429) (L 133464 407 20) (L 133135 394 39) (L 133393 407 14) (L 133140 394 40) (L 133411 407 15) (L 133144 394 41) (L 133431 407 16) (L 133154 394 42) (L 133447 407 17) (L 133168 394 43) (L 133449 407 18)).
Definition suppressed p:=map id [csr p;e p;b p;m p;w p;sret p].
Lemma verified i:(i<8)%nat ->
 let p:=pins i in let x:=StqFastTypePins.port i in let q:=queue x in let v:=bits x in
 drives (cmp p) 1 (test q 115) /\
 drives (ff p) 1 (VExprBinOp VBinBOr (tap_expr 1 (t q 43 23)) (tap_expr 1 (t q 43 24))) /\
 drives (inv p) 1 (VExprUniOp VUniNeg (RV.resize 1 (op (ff p)))) /\
 drives (sys p) 1 (band (op (cmp p)) (op (inv p))) /\
 drives (cc p) 1 (band (op (cmp p)) (op (ff p))) /\
 atwidth (side p) 1 /\
 drives (csr p) 1 (band (op (cc p)) (op (side p))) /\
 drives (seven p) 1 (VExprBinOp VBinEq (tap_expr 7 (t q 43 36)) (RV.lit 7 9)) /\
 drives (three p) 1 (VExprUniOp VUniNot (tap_expr 3 (t q 43 23))) /\
 drives (mid p) 1 (band (op (seven p)) (op (three p))) /\
 drives (rd p) 1 (VExprUniOp VUniNot (tap_expr 5 (t q 43 18))) /\
 drives (qual p) 1 (band (op (mid p)) (op (rd p))) /\
 drives (sf p) 1 (band (op (sys p)) (op (qual p))) /\
 drives (ce p) 1 (VExprBinOp VBinEq (tap_expr 32 (t q 43 11)) (RV.lit 32 115)) /\
 drives (e p) 1 (band (op (sys p)) (op (ce p))) /\
 drives (cb p) 1 (VExprBinOp VBinEq (tap_expr 32 (t q 43 11)) (RV.lit 32 1048691)) /\
 drives (b p) 1 (band (op (sys p)) (op (cb p))) /\
 drives (cm p) 1 (VExprBinOp VBinEq (tap_expr 32 (t q 43 11)) (RV.lit 32 807403635)) /\
 drives (m p) 1 (band (op (sys p)) (op (cm p))) /\
 drives (cw p) 1 (VExprBinOp VBinEq (tap_expr 32 (t q 43 11)) (RV.lit 32 273678451)) /\
 drives (w p) 1 (band (op (sys p)) (op (cw p))) /\
 drives (cs p) 1 (VExprBinOp VBinEq (tap_expr 32 (t q 43 11)) (RV.lit 32 270532723)) /\
 drives (sret p) 1 (band (op (sys p)) (op (cs p))) /\
 check (suppressed p) (id (sf p)) v=true /\ expect (id (sf p)) v=24.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
End PipelineSfencePins.
