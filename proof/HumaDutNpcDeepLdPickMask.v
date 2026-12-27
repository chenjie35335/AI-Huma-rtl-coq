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
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.
Module NpcDeepLdPickMask.
Definition pages:=[157;160;161;162;167;190;191;193;195;196;198;217;221;246;247;250;251;266;267;268;269;270;277;278;279;286;287;288;295;296;298;302;306;309;318;323;325;330;335;339;343;346;348;352;355;356;357;358;359;360;365;378;380;381;383;384;387;389;391;393;399;403;406;411;415;417;418;420;427;431;433;436;440;443;447;451;452;455;456;458;463;465;467;471;473;475;478;481;482]%nat.
Definition memo := map (fun n=>existsb (Z.eqb (Z.of_nat n)) (map Z.of_nat pages)) (seq 0 860).
Import StqFastTypeScMask StqFastTypeScCert.
Definition selection i:=nth i [(L 95129 156 74);(L 95207 196 778);(L 95285 268 120);(L 95362 295 235)] (L 0 0 0).
Definition encoder i:=nth i [(L 95196 393 53);(L 95274 431 229);(L 95351 456 856);(L 95430 482 638)] (L 0 0 0).
Definition bottom i:=nth i [(L 95130 157 129);(L 95208 198 19);(L 95286 268 497);(L 95364 296 554)] (L 0 0 0).
Definition chains:=[[(L 95131 160 239);(L 95132 161 362);(L 95133 162 290);(L 95134 167 13);(L 95135 190 22);(L 95136 191 0);(L 95137 193 226);(L 95139 195 285);(L 95140 196 777);(L 95141 198 18);(L 95142 217 50);(L 95143 221 571);(L 95144 246 9);(L 95145 247 340);(L 95146 250 372);(L 95147 251 318);(L 95148 266 153);(L 95149 267 695);(L 95150 268 118);(L 95151 268 495);(L 95152 269 618);(L 95153 270 448);(L 95155 277 118);(L 95156 278 681);(L 95157 279 538);(L 95158 286 57);(L 95159 287 126);(L 95160 288 229);(L 95161 295 232);(L 95162 296 551);(L 95163 298 1084);(L 95164 302 860);(L 95165 306 531);(L 95166 309 305);(L 95167 318 410);(L 95168 323 256);(L 95169 325 517);(L 95171 330 77);(L 95172 335 151);(L 95173 339 633);(L 95174 343 469);(L 95175 346 481);(L 95176 348 571);(L 95177 352 389);(L 95178 355 529);(L 95179 356 351);(L 95180 357 363);(L 95181 358 353);(L 95182 359 116);(L 95183 360 115);(L 95184 360 547);(L 95185 365 148);(L 95188 378 48);(L 95189 380 234);(L 95190 381 609);(L 95191 383 777);(L 95192 384 1195);(L 95193 387 220);(L 95194 389 103);(L 95195 391 635);(L 95196 393 53)];[(L 95209 217 51);(L 95210 221 572);(L 95211 246 10);(L 95212 247 341);(L 95214 250 373);(L 95215 251 319);(L 95216 266 154);(L 95217 267 696);(L 95218 268 119);(L 95219 268 496);(L 95220 269 619);(L 95221 270 449);(L 95222 277 119);(L 95223 278 682);(L 95224 279 539);(L 95225 286 58);(L 95226 287 127);(L 95227 288 230);(L 95228 295 233);(L 95230 296 552);(L 95231 298 1085);(L 95232 302 861);(L 95233 306 532);(L 95234 309 306);(L 95236 318 411);(L 95237 323 257);(L 95238 325 518);(L 95239 330 78);(L 95240 335 152);(L 95241 339 634);(L 95242 343 470);(L 95243 346 482);(L 95244 348 572);(L 95245 352 390);(L 95247 355 530);(L 95248 356 352);(L 95249 357 364);(L 95250 358 354);(L 95251 359 117);(L 95252 360 116);(L 95253 360 548);(L 95254 365 149);(L 95255 378 49);(L 95256 380 235);(L 95257 381 610);(L 95258 383 778);(L 95259 384 1196);(L 95260 387 221);(L 95261 389 104);(L 95263 391 636);(L 95264 393 54);(L 95265 399 214);(L 95266 403 353);(L 95267 406 637);(L 95268 411 676);(L 95269 415 841);(L 95270 417 175);(L 95271 418 791);(L 95272 420 653);(L 95273 427 690);(L 95274 431 229)];[(L 95287 269 620);(L 95288 270 450);(L 95290 277 120);(L 95291 278 683);(L 95292 279 540);(L 95293 286 59);(L 95294 287 128);(L 95295 288 231);(L 95296 295 234);(L 95297 296 553);(L 95298 298 1086);(L 95299 302 862);(L 95300 306 533);(L 95301 309 307);(L 95302 318 412);(L 95303 323 258);(L 95304 325 519);(L 95306 330 79);(L 95307 335 153);(L 95308 339 635);(L 95309 343 471);(L 95310 346 483);(L 95311 348 573);(L 95312 352 391);(L 95313 355 531);(L 95314 356 353);(L 95315 357 365);(L 95316 358 355);(L 95317 359 118);(L 95318 360 117);(L 95319 360 549);(L 95320 365 150);(L 95322 378 50);(L 95323 380 236);(L 95324 381 611);(L 95325 383 779);(L 95326 384 1197);(L 95327 387 222);(L 95328 389 105);(L 95329 391 637);(L 95330 393 55);(L 95331 399 215);(L 95332 403 354);(L 95333 406 638);(L 95334 411 677);(L 95335 415 842);(L 95336 417 176);(L 95338 418 792);(L 95339 420 654);(L 95340 427 691);(L 95341 431 230);(L 95342 433 464);(L 95343 436 767);(L 95344 440 485);(L 95345 443 418);(L 95346 447 391);(L 95347 451 182);(L 95348 451 782);(L 95349 452 815);(L 95350 455 254);(L 95351 456 856)];[(L 95365 298 1087);(L 95366 302 863);(L 95367 306 534);(L 95368 309 308);(L 95369 318 413);(L 95370 323 259);(L 95371 325 520);(L 95372 330 80);(L 95373 335 154);(L 95374 339 636);(L 95375 343 472);(L 95376 346 484);(L 95377 348 574);(L 95378 352 392);(L 95380 355 532);(L 95381 356 354);(L 95382 357 366);(L 95383 358 356);(L 95384 359 119);(L 95386 360 118);(L 95387 360 550);(L 95388 365 151);(L 95389 378 51);(L 95390 380 237);(L 95391 381 612);(L 95392 383 780);(L 95393 384 1198);(L 95394 387 223);(L 95395 389 106);(L 95397 391 638);(L 95398 393 56);(L 95399 399 216);(L 95400 403 355);(L 95401 406 639);(L 95402 411 678);(L 95403 415 843);(L 95404 417 177);(L 95405 418 793);(L 95406 420 655);(L 95407 427 692);(L 95408 431 231);(L 95409 433 465);(L 95410 436 768);(L 95411 440 486);(L 95413 443 419);(L 95414 447 392);(L 95415 451 183);(L 95416 451 783);(L 95417 452 816);(L 95418 455 255);(L 95419 456 857);(L 95420 458 360);(L 95421 463 213);(L 95422 465 208);(L 95423 467 367);(L 95424 471 46);(L 95425 473 305);(L 95426 475 131);(L 95427 478 35);(L 95429 481 756);(L 95430 482 638)]].
Definition ports j:=combine (nth j chains []) (map snd StqFastTypeScCert.ports).
Lemma shape j : (j<4)%nat -> atwidth (selection j) 64.
Proof. intro J. do 4 (destruct j;[vm_compute;auto|]);lia. Qed.
Section Port.
Variable j:nat.
Hypothesis J:(j<4)%nat.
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
Fixpoint verify (f:ResultCheck.lookup_fn) i l ps :=
 match ps with
 | [] => (i=?64) && (id l=?id (encoder j))
 | (r,p)::ts=>(i<?64) && legal p && (width p=?6) && (num p true=?i) && (num p false=?0) &&
    NpcBankCheck.drive f r 6 (VExprBinOp VBinBOr (op l) (expr p i)) && verify f (i+1) r ts
 end.
Lemma extract i l ps : verify (ResultCheck.cache memo) i l ps=true -> ok i l ps.
Proof.
 revert i l. induction ps as [|[r p] ps IH];intros i l;cbn [verify ok].
 - rewrite andb_true_iff,!Z.eqb_eq;auto.
 - rewrite !andb_true_iff,Z.ltb_lt,!Z.eqb_eq. intros [[[[[[A B] C] D] E] F] G].
   exact (conj A (conj (conj (sound _ B) (conj C (conj D E)))
    (conj (NpcBankCheck.drive_ok _ _ _ _ F) (IH _ _ G)))).
Qed.
End Port.
Lemma checked : let f:=ResultCheck.cache memo in
 forallb (fun j=>verify j f 3 (bottom j) (ports j)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma cert j : (j<4)%nat -> ok j 3 (bottom j) (ports j).
Proof. intro J. apply extract. exact (proj1 (forallb_forall _ _) checked j ltac:(apply in_seq;lia)). Qed.
End NpcDeepLdPickMask.
