From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Local Open Scope Z_scope.

From Huma Require Import HumaDutReadZero.

Local Open Scope Z_scope.

Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPrfBank HumaDutPrfPort.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaNative HumaDutResultCheck HumaDutResult.
From Huma Require Import HumaDutNpcDeepLdIqPrf.
Module PipelineLoadPrfPort.
Import ReadZero NpcDeepLdIqPrf.
Definition paths:=[
 (Path (L 22296 395 32) (L 46251 402 506) (L 46252 402 507) (L 46254 405 172) (L 44719 402 463) (L 44720 405 127) (L 44721 405 128) (L 44722 408 75) (L 44723 415 36) (L 362196 0 34) (L 362197 0 35) (L 46257 508 493) (L 46258 644 158) (L 333240 648 483) (L 382709 8 2113) (L 333241 649 560) (L 333242 650 795));
 (Path (L 22454 418 55) (L 46445 419 876) (L 46446 419 877) (L 46447 426 58) (L 44724 419 833) (L 44725 426 13) (L 44726 426 14) (L 44727 428 209) (L 44728 433 32) (L 362198 0 36) (L 362199 0 37) (L 46450 508 494) (L 46451 644 159) (L 333046 648 484) (L 382648 8 2052) (L 333047 649 561) (L 333048 650 796));
 (Path (L 22613 439 518) (L 46639 442 452) (L 46640 442 453) (L 46641 446 150) (L 44729 442 409) (L 44730 446 105) (L 44731 446 106) (L 44732 449 31) (L 44733 451 615) (L 362200 0 38) (L 362201 0 39) (L 46644 508 495) (L 46645 644 160) (L 332980 648 485) (L 382637 8 2041) (L 332981 649 562) (L 332982 650 797));
 (Path (L 22774 454 401) (L 46831 456 520) (L 46832 456 521) (L 46833 458 153) (L 44734 456 477) (L 44735 458 108) (L 44736 458 109) (L 44737 462 86) (L 44738 465 46) (L 362202 0 40) (L 362203 0 41) (L 46836 508 496) (L 46837 644 161) (L 332904 648 486) (L 382618 8 2022) (L 332905 649 563) (L 332906 650 798))].
Definition pages:=[395;402;405;408;415;418;419;426;428;433;439;442;446;449;451;454;456;458;462;465;508;644;648;649;650]%nat.
Definition lane u:=nth u paths (Path (L 22296 395 32) (L 46251 402 506) (L 46252 402 507) (L 46254 405 172) (L 44719 402 463) (L 44720 405 127) (L 44721 405 128) (L 44722 408 75) (L 44723 415 36) (L 362196 0 34) (L 362197 0 35) (L 46257 508 493) (L 46258 644 158) (L 333240 648 483) (L 382709 8 2113) (L 333241 649 560) (L 333242 650 795)).
Local Definition port r := Result.P (id r) (ReadZero.page r) (idx r).
Local Definition atw_b f r := ResultCheck.atw_b f (port r).
Local Definition drives_b f r := ResultCheck.drives_b f (port r).
Definition check f b p:=
 atw_b f (arg p) 165 &&
 drives_b f (unused p) 1 (VExprUniOp VUniNot (pin p (vbit b) 1)) &&
 drives_b f (zero p) 1 (VExprUniOp VUniNot (pin p (offset7 b) 7)) &&
 drives_b f (blank p) 1 (VExprBinOp VBinLOr (op (unused p)) (op (zero p))) &&
 drives_b f (index8 p) 8 (inv p b) &&

 drives_b f (shift p) 32 (PrfBank.shift (id(index8 p))) &&
 drives_b f (mid p) 32 (VExprCond (op (legal p)) (op (shift p)) (op (fill1 p))) &&
 drives_b f (bank p) 32 (VExprCond (PrfPort.high (id(index8 p))) (op (mid p)) (op(fill2 p))) &&
 atw_b f (byp p) 1 &&
 atw_b f (src p) 32 &&
 drives_b f (res p) 32 (VExprCond (op (byp p)) (op(src p)) (op(bank p))) &&
 drives_b f (masked p) 32 (VExprCond (op(blank p)) (op(junk p)) (op(res p))) &&
 drives_b f (outp p) 32 (VExprCond (op(blank p)) (RV.lit 32 0) (op(masked p))).
Definition bitmap:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) pages) (seq 0 651).
Lemma checked : let f:=ResultCheck.cache bitmap in forallb (fun u=>check f false (lane u)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition inputs_at : ResultCheck.lookup_fn :=
 let table := ResultCheck.decode (List.repeat true 10) inputs in
 fun p i => match nth_error table p with Some (Some es) => nth_error es i | _=> row_at inputs p i end.
Local Lemma inputs_ok p i: inputs_at p i = row_at inputs p i.
Proof.
 unfold inputs_at. destruct (nth_error (ResultCheck.decode _ _) p) as [[es|]|] eqn:E;try reflexivity.
 destruct (ResultCheck.agrees _ _ _ _ E) as (s & A & B). unfold row_at. now rewrite A,B.
Qed.
Local Definition filler (f:ResultCheck.lookup_fn) l := match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k _ _ None _) => k=id l | _ => False end.
Local Lemma filler_ok l : filler inputs_at l -> PrfPort.filler l.
Proof. unfold filler. rewrite inputs_ok. exact (fun X=>X). Qed.
Lemma special u : (u<4)%nat -> let p:=lane u in
 drives (legal p) 1 (PrfPort.legal_index (id (index8 p))) /\
 PrfPort.filler (fill1 p) /\ PrfPort.filler (fill2 p) /\ PrfPort.filler (junk p).
Proof.
 intro U. repeat apply conj;try apply filler_ok;do 4 (destruct u;[vm_compute;reflexivity|]);lia.
Qed.
Local Lemma sound ps b p :
 check (ResultCheck.cache ps) b p=true ->
 drives (legal p) 1 (PrfPort.legal_index (id (index8 p))) -> wired b p.
Proof.
 unfold check. rewrite !andb_true_iff. intros H E.
 repeat match goal with H:_ /\ _ |- _ => destruct H end.
 unfold wired. repeat apply conj.
 all: match goal with
 | H: atw_b _ ?r ?w=true |- atwidth ?r ?w => exact (ResultCheck.atw_ok _ _ _ H)
 | H: drives_b _ ?r ?w ?e=true |- drives ?r ?w ?e => exact (ResultCheck.drives_ok _ _ _ _ H)
 | _=>exact E
 end.
Qed.
Lemma circuit u : (u<4)%nat -> wired false (lane u).
Proof.
 intro U. pose proof checked as T. cbv zeta in T.
 rewrite forallb_forall in T. specialize (T u ltac:(apply in_seq;lia)).
 exact (sound _ _ _ T (proj1 (special u U))).
Qed.
End PipelineLoadPrfPort.
