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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerOrigin HumaDutLdOwnerShift
 HumaDutWbRobMask HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBDispatch
 HumaDutWbRobEnqueue HumaDutRobDoneDispatch HumaDutNpcDeepLdCut.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass LdOwnerMatrixRead LdOwnerShift.
Module NpcDeepLdBranches.
Definition taps:=[
[Route (Pin 225453 457 156) (Pin 225468 460 142) (Pin 225469 475 338);Route (Pin 225452 457 130) (Pin 225466 460 66) (Pin 225467 473 370);Route (Pin 225451 457 104) (Pin 225464 460 6) (Pin 225465 471 113);Route (Pin 225450 457 78) (Pin 225462 459 233) (Pin 225463 468 59);Route (Pin 225449 457 52) (Pin 225460 459 173) (Pin 225461 465 271);Route (Pin 225448 457 26) (Pin 225458 459 113) (Pin 225459 463 403);Route (Pin 225447 455 295) (Pin 225456 457 0) (Pin 225457 458 422);Route (Pin 225446 440 612) (Pin 225455 444 73) (Pin 225455 444 73)];
[Route (Pin 225411 457 155) (Pin 225427 460 140) (Pin 225428 475 337);Route (Pin 225410 457 129) (Pin 225425 460 65) (Pin 225426 473 369);Route (Pin 225409 457 103) (Pin 225422 460 5) (Pin 225424 471 112);Route (Pin 225408 457 77) (Pin 225420 459 232) (Pin 225421 468 58);Route (Pin 225407 457 51) (Pin 225418 459 172) (Pin 225419 465 270);Route (Pin 225406 457 25) (Pin 225416 459 112) (Pin 225417 463 402);Route (Pin 225405 455 294) (Pin 225414 456 931) (Pin 225415 458 421);Route (Pin 225404 440 611) (Pin 225413 444 72) (Pin 225413 444 72)];
[Route (Pin 225370 457 154) (Pin 225386 460 138) (Pin 225387 475 336);Route (Pin 225369 457 128) (Pin 225384 460 64) (Pin 225385 473 368);Route (Pin 225368 457 102) (Pin 225382 460 4) (Pin 225383 471 111);Route (Pin 225367 457 76) (Pin 225380 459 231) (Pin 225381 468 57);Route (Pin 225366 457 50) (Pin 225378 459 171) (Pin 225379 465 269);Route (Pin 225365 457 24) (Pin 225375 459 111) (Pin 225376 463 401);Route (Pin 225364 455 293) (Pin 225373 456 930) (Pin 225374 458 420);Route (Pin 225363 440 610) (Pin 225372 444 71) (Pin 225372 444 71)];
[Route (Pin 225329 457 153) (Pin 225345 460 136) (Pin 225346 475 335);Route (Pin 225328 457 127) (Pin 225343 460 63) (Pin 225344 473 367);Route (Pin 225327 457 101) (Pin 225340 460 3) (Pin 225342 471 110);Route (Pin 225326 457 75) (Pin 225338 459 230) (Pin 225339 468 56);Route (Pin 225325 457 49) (Pin 225336 459 170) (Pin 225337 465 268);Route (Pin 225324 457 23) (Pin 225334 459 110) (Pin 225335 463 400);Route (Pin 225322 455 292) (Pin 225332 456 929) (Pin 225333 458 419);Route (Pin 225321 440 609) (Pin 225331 444 70) (Pin 225331 444 70)];
[Route (Pin 225287 457 152) (Pin 225303 460 134) (Pin 225304 475 334);Route (Pin 225286 457 126) (Pin 225301 460 62) (Pin 225302 473 366);Route (Pin 225285 457 100) (Pin 225299 460 2) (Pin 225300 471 109);Route (Pin 225284 457 74) (Pin 225297 459 229) (Pin 225298 468 55);Route (Pin 225283 457 48) (Pin 225295 459 169) (Pin 225296 465 267);Route (Pin 225282 457 22) (Pin 225292 459 109) (Pin 225293 463 399);Route (Pin 225281 455 291) (Pin 225290 456 928) (Pin 225291 458 418);Route (Pin 225280 440 608) (Pin 225289 444 69) (Pin 225289 444 69)];
[Route (Pin 225245 457 151) (Pin 225261 460 132) (Pin 225262 475 333);Route (Pin 225244 457 125) (Pin 225259 460 61) (Pin 225260 473 365);Route (Pin 225243 457 99) (Pin 225257 460 1) (Pin 225258 471 108);Route (Pin 225242 457 73) (Pin 225255 459 228) (Pin 225256 468 54);Route (Pin 225241 457 47) (Pin 225253 459 168) (Pin 225254 465 266);Route (Pin 225240 457 21) (Pin 225251 459 108) (Pin 225252 463 398);Route (Pin 225239 455 290) (Pin 225249 456 927) (Pin 225250 458 417);Route (Pin 225238 440 607) (Pin 225247 444 68) (Pin 225247 444 68)];
[Route (Pin 225204 457 150) (Pin 225219 460 130) (Pin 225220 475 332);Route (Pin 225202 457 124) (Pin 225217 460 60) (Pin 225218 473 364);Route (Pin 225201 457 98) (Pin 225215 460 0) (Pin 225216 471 107);Route (Pin 225200 457 72) (Pin 225213 459 227) (Pin 225214 468 53);Route (Pin 225199 457 46) (Pin 225211 459 167) (Pin 225212 465 265);Route (Pin 225198 457 20) (Pin 225209 459 107) (Pin 225210 463 397);Route (Pin 225197 455 289) (Pin 225207 456 926) (Pin 225208 458 416);Route (Pin 225196 440 606) (Pin 225206 444 67) (Pin 225206 444 67)];
[Route (Pin 225162 457 149) (Pin 225178 460 128) (Pin 225179 475 331);Route (Pin 225161 457 123) (Pin 225176 460 59) (Pin 225177 473 363);Route (Pin 225160 457 97) (Pin 225173 459 286) (Pin 225175 471 106);Route (Pin 225159 457 71) (Pin 225171 459 226) (Pin 225172 468 52);Route (Pin 225158 457 45) (Pin 225169 459 166) (Pin 225170 465 264);Route (Pin 225157 457 19) (Pin 225167 459 106) (Pin 225168 463 396);Route (Pin 225155 455 288) (Pin 225165 456 925) (Pin 225166 458 415);Route (Pin 225154 440 605) (Pin 225164 444 66) (Pin 225164 444 66)]].
Definition fill g:=let x:=ref g in let y:=join 2 1 x x in
 let z:=join 4 2 y y in let k:=join 8 4 z z in let l:=join 16 8 k k in join 32 16 l l.
Definition send g p:=VExprBinOp VBinBAnd (StqFastTypeQBMatrix.encode (ordinal p)) (fill g).
Definition merge a b:=VExprBinOp VBinBOr (ref a) (ref b).
Definition test:=(StqFastTypeQBMatrix.ok (WbRobMask.cache [444;456;458;459;460;463;465;468;471;473;475]%nat)).
Definition site x y p:=go x=go y /\ (ordinal p<8)%nat /\ test (data y) (send (go x) p)=true.
Fixpoint tree xs ys ps {struct ps}:Prop := match xs,ys,ps with
 | [x],[y],[p]=>site x y p /\ union y=data y
 | x::xx,y::z::yy,p::pp=>site x y p /\ test (union y) (merge (union z) (data y))=true /\ tree xx (z::yy) pp
 | _,_,_=>False end.
Definition path r ys xs:=tree xs ys lanes /\ br r=match ys with []=>en r|y::_=>union y end.
Fixpoint paths rs ss ts:Prop:=match rs,ss,ts with
 | [],[],[]=>True
 | r::rr,s::sr,t::tr=>path r s t /\ paths rr sr tr
 | _,_,_=>False end.
Lemma checked:paths LdOwnerPaths.lanes taps matrix.
Proof. vm_compute;repeat split;try reflexivity;lia. Qed.
Lemma split_rows rs ss ts ii:Forall2 certified rs (List.combine ii ts) -> paths rs ss ts ->
 forall r,In r rs -> exists i xs ys,certified r (i,xs) /\ path r ys xs.
Proof.
 revert ss ts ii. induction rs as [|a rs IH];[intros ss ts ii V W r E;contradiction|].
 intros [|y yy] [|x xx] [|i ii] V W r E;try contradiction;inversion V;subst.
 destruct W as [B C]. destruct E as [->|E];[exists i,x,y;auto|eapply IH;eauto].
Qed.
Lemma slot r:In r LdOwnerPaths.lanes -> exists i xs ys,certified r (i,xs) /\ path r ys xs.
Proof. exact (split_rows _ _ _ _ validated checked r). Qed.
End NpcDeepLdBranches.
