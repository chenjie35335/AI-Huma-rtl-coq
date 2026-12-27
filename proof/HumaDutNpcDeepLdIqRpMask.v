From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero Select.

From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutReclaim HumaDutLoadAddress.
From Huma Require Import HumaDutStqFastTypeScMask HumaDutStqFastTypeScCert.
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.
Module NpcDeepLdIqRpMask.
Definition pages:=[343;346;348;352;355;356;357;358;359;360;365;378;380;381;383;384;386;388;391;392;395;403;406;411;415;417;418;420;427;431;433;436;440;443;447;451;452;455;456;458;463;465;467;471;473;475;478;481;482;484;486;487;493;501;502;503;504;505;508;510;513;516;518;520;522;523;524;526;530;532;535;538;539;543;563;567;569;571;573;575;578;584;585;618;619;621;622]%nat.
Definition memo := map (fun n=>existsb (Z.eqb (Z.of_nat n)) (map Z.of_nat pages)) (seq 0 860).
Import StqFastTypeScMask StqFastTypeScCert.
Definition selection:=fun i=>nth i [(L 157147 334 23);(L 157228 359 101);(L 157309 388 255);(L 157391 420 524)] (L 0 0 0).
Definition encoder:=fun i=>nth i [(L 157217 504 523);(L 157298 524 549);(L 157378 569 373);(L 157462 622 17)] (L 0 0 0).
Definition bottom:=fun i=>nth i [(L 157149 339 183);(L 157230 360 101);(L 157311 391 375);(L 157393 427 561)] (L 0 0 0).
Definition chains:=[[(L 157150 343 22);(L 157151 346 74);(L 157152 348 248);(L 157153 352 205);(L 157154 355 282);(L 157155 356 170);(L 157157 357 312);(L 157158 358 142);(L 157159 359 100);(L 157160 360 100);(L 157161 360 467);(L 157162 365 133);(L 157163 378 34);(L 157164 380 155);(L 157165 381 595);(L 157166 383 764);(L 157168 384 228);(L 157169 386 210);(L 157170 388 253);(L 157171 391 373);(L 157172 392 805);(L 157173 395 564);(L 157174 403 220);(L 157175 406 504);(L 157176 411 543);(L 157177 415 709);(L 157179 417 43);(L 157180 418 659);(L 157181 420 521);(L 157182 427 558);(L 157183 431 224);(L 157185 433 456);(L 157186 436 763);(L 157187 440 481);(L 157188 443 414);(L 157189 447 387);(L 157191 451 178);(L 157192 451 778);(L 157193 452 811);(L 157194 455 250);(L 157195 456 852);(L 157196 458 352);(L 157197 463 209);(L 157198 465 204);(L 157199 467 363);(L 157200 471 42);(L 157202 473 301);(L 157203 475 127);(L 157204 478 31);(L 157205 481 752);(L 157206 482 634);(L 157207 484 34);(L 157208 486 188);(L 157209 487 224);(L 157210 493 63);(L 157211 501 152);(L 157213 501 761);(L 157214 502 494);(L 157215 502 928);(L 157216 503 778);(L 157217 504 523)];
[(L 157231 360 468);(L 157232 365 134);(L 157233 378 35);(L 157234 380 156);(L 157236 381 596);(L 157237 383 765);(L 157238 384 229);(L 157239 386 211);(L 157240 388 254);(L 157242 391 374);(L 157243 392 806);(L 157244 395 565);(L 157245 403 221);(L 157246 406 505);(L 157247 411 544);(L 157248 415 710);(L 157249 417 44);(L 157250 418 660);(L 157251 420 522);(L 157252 427 559);(L 157253 431 225);(L 157254 433 457);(L 157255 436 764);(L 157256 440 482);(L 157257 443 415);(L 157258 447 388);(L 157259 451 179);(L 157260 451 779);(L 157261 452 812);(L 157263 455 251);(L 157264 456 853);(L 157265 458 353);(L 157266 463 210);(L 157267 465 205);(L 157269 467 364);(L 157270 471 43);(L 157271 473 302);(L 157272 475 128);(L 157273 478 32);(L 157275 481 753);(L 157276 482 635);(L 157277 484 35);(L 157278 486 189);(L 157279 487 225);(L 157280 493 64);(L 157281 501 153);(L 157282 501 762);(L 157283 502 495);(L 157284 502 929);(L 157286 503 779);(L 157287 504 524);(L 157288 505 482);(L 157289 508 471);(L 157290 510 1169);(L 157291 513 24);(L 157292 516 93);(L 157293 518 478);(L 157294 520 497);(L 157295 522 168);(L 157297 523 508);(L 157298 524 549)];
[(L 157312 392 807);(L 157313 395 566);(L 157314 403 222);(L 157315 406 506);(L 157316 411 545);(L 157317 415 711);(L 157319 417 45);(L 157320 418 661);(L 157321 420 523);(L 157322 427 560);(L 157323 431 226);(L 157324 433 458);(L 157325 436 765);(L 157326 440 483);(L 157327 443 416);(L 157328 447 389);(L 157329 451 180);(L 157330 451 780);(L 157331 452 813);(L 157332 455 252);(L 157333 456 854);(L 157334 458 354);(L 157335 463 211);(L 157336 465 206);(L 157337 467 365);(L 157338 471 44);(L 157339 473 303);(L 157340 475 129);(L 157341 478 33);(L 157342 481 754);(L 157343 482 636);(L 157344 484 36);(L 157345 486 190);(L 157346 487 226);(L 157347 493 65);(L 157348 501 154);(L 157350 501 763);(L 157351 502 496);(L 157352 502 930);(L 157353 503 780);(L 157354 504 525);(L 157356 505 483);(L 157357 508 472);(L 157358 510 1170);(L 157359 513 25);(L 157360 516 94);(L 157362 518 479);(L 157363 520 498);(L 157364 522 169);(L 157365 523 509);(L 157366 524 550);(L 157368 526 280);(L 157369 530 66);(L 157370 532 943);(L 157371 535 483);(L 157372 538 301);(L 157374 539 869);(L 157375 543 60);(L 157376 563 33);(L 157377 567 133);(L 157378 569 373)];
[(L 157394 431 227);(L 157395 433 459);(L 157396 436 766);(L 157397 440 484);(L 157398 443 417);(L 157399 447 390);(L 157400 451 181);(L 157401 451 781);(L 157402 452 814);(L 157403 455 253);(L 157404 456 855);(L 157405 458 355);(L 157406 463 212);(L 157407 465 207);(L 157409 467 366);(L 157410 471 45);(L 157411 473 304);(L 157412 475 130);(L 157413 478 34);(L 157415 481 755);(L 157416 482 637);(L 157417 484 37);(L 157418 486 191);(L 157419 487 227);(L 157420 493 66);(L 157421 501 155);(L 157422 501 764);(L 157423 502 497);(L 157424 502 931);(L 157426 503 781);(L 157427 504 526);(L 157428 505 484);(L 157429 508 473);(L 157430 510 1171);(L 157432 513 26);(L 157433 516 95);(L 157434 518 480);(L 157435 520 499);(L 157436 522 170);(L 157437 523 510);(L 157438 524 551);(L 157439 526 281);(L 157440 530 67);(L 157441 532 944);(L 157443 535 484);(L 157444 538 302);(L 157445 539 870);(L 157446 543 61);(L 157447 563 34);(L 157450 567 134);(L 157451 569 374);(L 157452 571 1142);(L 157453 573 467);(L 157454 575 335);(L 157455 578 324);(L 157456 584 135);(L 157457 585 413);(L 157458 618 277);(L 157459 619 606);(L 157461 621 202);(L 157462 622 17)]].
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
End NpcDeepLdIqRpMask.
