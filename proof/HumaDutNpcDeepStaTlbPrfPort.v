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
Module NpcDeepStaTlbPrfPort.
Import ReadZero NpcDeepLdIqPrf.
Definition paths:=[
 (Path (L 27109 395 35) (L 47023 402 617) (L 47024 402 618) (L 47025 405 265) (L 44739 402 574) (L 44740 405 220) (L 44742 405 221) (L 44743 409 58) (L 44744 415 47) (L 362204 0 42) (L 362205 0 43) (L 47028 508 497) (L 47029 644 162) (L 332856 648 487) (L 382605 8 2009) (L 332857 649 564) (L 332858 650 799));
 (Path (L 27267 418 94) (L 47215 419 991) (L 47216 419 992) (L 47217 426 154) (L 44745 419 948) (L 44746 426 109) (L 44747 426 110) (L 44748 429 90) (L 44749 433 46) (L 362206 0 44) (L 362207 0 45) (L 47220 508 498) (L 47221 644 163) (L 332788 648 488) (L 382594 8 1998) (L 332789 649 565) (L 332790 650 800));
 (Path (L 27424 440 41) (L 47409 442 570) (L 47410 442 571) (L 47411 446 249) (L 44750 442 527) (L 44751 446 204) (L 44752 446 205) (L 44753 450 15) (L 44754 451 632) (L 362208 0 46) (L 362209 0 47) (L 47414 508 499) (L 47415 644 164) (L 332562 648 489) (L 382457 8 1861) (L 332563 649 566) (L 332564 650 801))].
Definition pages:=[395;402;405;409;415;418;419;426;429;433;440;442;446;450;451;508;644;648;649;650]%nat.
Definition lane u:=nth u paths (Path (L 27109 395 35) (L 47023 402 617) (L 47024 402 618) (L 47025 405 265) (L 44739 402 574) (L 44740 405 220) (L 44742 405 221) (L 44743 409 58) (L 44744 415 47) (L 362204 0 42) (L 362205 0 43) (L 47028 508 497) (L 47029 644 162) (L 332856 648 487) (L 382605 8 2009) (L 332857 649 564) (L 332858 650 799)).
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
Lemma checked : let f:=ResultCheck.cache bitmap in forallb (fun u=>check f false (lane u)) (seq 0 3)=true.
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
Lemma special u : (u<3)%nat -> let p:=lane u in
 drives (legal p) 1 (PrfPort.legal_index (id (index8 p))) /\
 PrfPort.filler (fill1 p) /\ PrfPort.filler (fill2 p) /\ PrfPort.filler (junk p).
Proof.
 intro U. repeat apply conj;try apply filler_ok;do 3 (destruct u;[vm_compute;reflexivity|]);lia.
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
Lemma circuit u : (u<3)%nat -> wired false (lane u).
Proof.
 intro U. pose proof checked as T. cbv zeta in T.
 rewrite forallb_forall in T. specialize (T u ltac:(apply in_seq;lia)).
 exact (sound _ _ _ T (proj1 (special u U))).
Qed.
End NpcDeepStaTlbPrfPort.
