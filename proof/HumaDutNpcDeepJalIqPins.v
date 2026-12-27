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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields ArbBus.
Module NpcDeepJalIqPins.
Record wires:=Mk { en:link; cj:link; jj:link; cb:link; jb:link; cr:link; jr:link; inner:link; mid:link; jmask:link; bmask:link; imm:link; take:link; atpc:link; dest:link }.
Definition routes := [Mk (L 160133 483 721) (L 160249 504 725) (L 160250 506 59) (L 160251 504 726) (L 160252 506 60) (L 160253 504 727) (L 160254 506 61) (L 329613 508 683) (L 329612 511 42) (L 160255 508 682) (L 160256 508 684) (L 160257 511 43) (L 160258 508 685) (L 160261 485 3) (L 160259 513 126);
 Mk (L 160144 483 722) (L 160262 504 728) (L 160263 506 62) (L 160264 504 729) (L 160265 506 63) (L 160266 504 730) (L 160267 506 64) (L 329608 508 687) (L 329607 511 44) (L 160268 508 686) (L 160269 508 688) (L 160270 511 45) (L 160271 508 689) (L 160274 485 4) (L 160272 513 128);
 Mk (L 160154 483 723) (L 160275 504 731) (L 160276 506 65) (L 160277 504 732) (L 160278 506 66) (L 160279 504 733) (L 160280 506 67) (L 329602 508 691) (L 329601 511 46) (L 160281 508 690) (L 160282 508 692) (L 160283 511 47) (L 160284 508 693) (L 160288 485 5) (L 160285 513 130);
 Mk (L 160165 483 724) (L 160289 504 734) (L 160290 506 68) (L 160291 504 735) (L 160292 506 69) (L 160293 504 736) (L 160294 506 70) (L 329597 508 695) (L 329596 511 48) (L 160296 508 694) (L 160297 508 696) (L 160298 511 49) (L 160299 508 697) (L 160303 485 6) (L 160300 513 132);
 Mk (L 160178 483 725) (L 160304 504 737) (L 160305 506 71) (L 160307 504 738) (L 160308 506 72) (L 160309 504 739) (L 160310 506 73) (L 329591 508 699) (L 329590 511 50) (L 160311 508 698) (L 160313 508 700) (L 160314 511 51) (L 160315 508 701) (L 160318 485 7) (L 160316 513 134);
 Mk (L 160188 483 726) (L 160320 504 740) (L 160321 506 74) (L 160322 504 741) (L 160324 506 75) (L 160325 504 742) (L 160326 506 76) (L 329584 508 703) (L 329583 511 52) (L 160327 508 702) (L 160328 508 704) (L 160330 511 53) (L 160331 508 705) (L 160334 485 8) (L 160332 513 136);
 Mk (L 160199 483 727) (L 160337 504 743) (L 160338 506 77) (L 160339 504 744) (L 160340 506 78) (L 160342 504 745) (L 160343 506 79) (L 329578 508 707) (L 329577 511 54) (L 160344 508 706) (L 160345 508 708) (L 160346 511 55) (L 160348 508 709) (L 160351 485 9) (L 160349 513 138);
 Mk (L 160210 483 728) (L 160353 504 746) (L 160354 506 80) (L 160355 504 747) (L 160356 506 81) (L 160358 504 748) (L 160359 506 82) (L 329572 508 711) (L 329571 511 56) (L 160360 508 710) (L 160361 508 712) (L 160362 511 57) (L 160364 508 713) (L 160367 485 10) (L 160365 513 140)].
Definition path l:=nth (Z.to_nat l) routes (hd (Mk (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) routes).
Definition pin t:=L (key t) (Bus.page t) (Bus.index t).
Definition piece q i w:=Wire w (t q 32 i).
Definition fmt1 q := (Cat (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1)))) (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 12 8) (piece q 20 1)) (Cat (piece q 21 10) (Zero 1))))).
Definition fmt3 q := (Cat (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1)))) (Cat (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1)))) (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 7 1) (piece q 25 6)) (Cat (piece q 8 4) (Zero 1)))))).
Lemma shapes q: atwidth q 32 -> valid (fmt1 q) /\ valid (fmt3 q).
Proof.
 intro T. cbn [fmt1 fmt3 piece valid width].
 unfold proper. cbn [t Bus.offset Bus.size key Bus.page Bus.index].
 repeat first [assumption | split | lia].
Qed.
Lemma part st q i w:val st (piece q i w)=StatusBits.field (word st (id q)) i w.
Proof. reflexivity. Qed.
Import NpcNextDirect.
Lemma jump st q : val st (fmt1 q)=offset_j (word st (id q)).
Proof.
 unfold fmt1;cbn [val width]; repeat rewrite part. unfold offset_j,NpcNextField.field. set (x:=word st (id q)).
 set (s:=StatusBits.field x 31 1). pose proof (NpcDeepFormats.sign x) as S. fold s in S.
 set (u:=parts (parts (StatusBits.field x 12 8) (StatusBits.field x 20 1) 8 1)
   (parts (StatusBits.field x 21 10) 0 10 1) 9 11).
 assert (U:0<=u<2^20) by (unfold u;exact (ArbBus.range _ _ 9 11 ltac:(lia) ltac:(lia))).
 rewrite (NpcDeepFormats.upper s 11 S (or_intror eq_refl)).
 replace (11+1) with (8+4) by reflexivity. replace 12 with (8+4) by reflexivity.
 rewrite <- (NpcDeepFormats.append 8 4 20 s u ltac:(lia) ltac:(lia) ltac:(lia) S U).
 assert (s=0 \/ s=1) as [->| ->] by lia;reflexivity.
Qed.

Definition active st l:=flag st (id (en (path l)))=true.
Definition raw st l:=word st (key (inst l)).
End NpcDeepJalIqPins.
