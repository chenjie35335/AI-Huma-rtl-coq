From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.
From Huma Require Import HumaDutFtqPcIndex.
Import FtqPcIndex.
From Huma Require Import HumaDutNpcDeepIndex.
From Huma Require Import HumaDutNpcDeepPorts HumaDutPipelineImmediateLatch HumaDutGprIqLayout.
Module PipelineImmediatePcPort.
Import NpcDeepIndex NpcDeepPorts.
Definition link_at u:=nth u [(L 16304 395 28);(L 16463 418 14);(L 16623 439 474);(L 16780 454 354);(L 16937 470 689);(L 17093 483 890)] (L 0 0 0).
Definition issue u n := Tap (GprIqLayout.arg u) 165
  (Some (if n =? 6 then 131 else 128)) (ReadZero.page (link_at u)) (idx (link_at u)).
Lemma ready u:(u<6)%nat -> forall n,n=3 \/ n=6 -> proper n (issue u n).
Proof. intros U n [->| ->];do 6 (destruct u;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition ports u:=nth u [
 ((Port (L 129227 402 355) (L 129228 405 120) (L 129191 405 117) (L 129192 408 66) (L 129195 415 27) 362676 372), (Port (L 129190 402 354) (L 129201 405 116) (L 129205 416 423) (L 129206 418 52) (L 129207 419 811) 362678 374));
 ((Port (L 129336 419 720) (L 129345 426 3) (L 129234 426 0) (L 129235 428 197) (L 129236 433 20) 362686 382), (Port (L 129232 419 719) (L 129237 425 216) (L 129238 436 337) (L 129239 439 512) (L 129240 442 384) 362688 384));
 ((Port (L 129427 442 293) (L 129430 446 92) (L 129361 446 89) (L 129365 449 16) (L 129368 451 600) 362696 392), (Port (L 129356 442 292) (L 129372 446 88) (L 129373 452 642) (L 129376 454 392) (L 129386 456 449) 362698 394));
 ((Port (L 129522 456 358) (L 129525 458 92) (L 129459 458 89) (L 129460 462 70) (L 129465 465 30) 362706 402), (Port (L 129446 456 357) (L 129471 458 88) (L 129472 466 681) (L 129473 470 727) (L 129476 473 262) 362708 404));
 ((Port (L 129628 473 171) (L 129637 475 90) (L 129548 475 87) (L 129549 477 209) (L 129554 481 719) 362716 412), (Port (L 129537 473 170) (L 129557 475 86) (L 129559 482 602) (L 129560 484 4) (L 129565 486 158) 362718 414));
 ((Port (L 129785 486 67) (L 129794 487 195) (L 129677 487 192) (L 129683 493 38) (L 129686 501 127) 362726 422), (Port (L 129665 486 66) (L 129689 487 191) (L 129693 501 538) (L 129701 502 261) (L 129711 502 828) 362728 424))] (bru false).
Lemma all_ports : map (fun u=>read_pair (ports u)) (seq O 6) =
  map (fun u=>plan (issue u) (ports u)) (seq O 6).
Proof. vm_compute. reflexivity. Qed.
Lemma wired_issue u:(u<6)%nat -> pair (issue u) (ports u).
Proof.
 intro U. apply accept. pose proof (f_equal (fun xs=>nth_error xs u) all_ports) as E.
 cbv beta in E. rewrite !nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) U) in E.
 exact (f_equal (fun o=>match o with Some t=>t | None=>read_pair (ports u) end) E).
Qed.
Lemma issuing d st u : observed d st -> routed d st -> (u<6)%nat ->
 word st (PipelineImmediateLatch.insn_pc u) = pc (issue u) st.
Proof.
  intros H U I. destruct (wired_issue _ I) as [P Q]. pose proof (read _ (ready u I) _ _ H _ _ U P Q) as E.
  do 6 (destruct u;[exact E|]);lia.
Qed.
End PipelineImmediatePcPort.
