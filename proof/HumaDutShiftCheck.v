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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExMulMask
 HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits.
From Huma Require Import HumaDutExAluAdd HumaDutExAluSelect HumaDutExAluCore HumaDutUpper.
From Huma Require Import HumaDutExImmediate HumaDutArbMerge.
From Huma Require Import HumaDutNpcNextCond HumaDutSeqCompare HumaDutReadTree.
From Huma Require Import HumaDutShiftRef HumaDutShiftBits.
From Huma Require Import HumaDutShiftPack.
From Huma Require Import HumaDutShiftFlip.
From Huma Require Import HumaDutShiftLane HumaDutResult HumaDutResultCheck.
Module ShiftCheck.
Import ShiftBits ShiftPack ExMulMask ExAluTree StatusBits ExAluLogic ShiftLane.
Definition loc f k p i w := ResultCheck.atw_b f (Result.P k p i) w.
Definition widthb f l := loc f (id l) (ReadZero.page l) (idx l).
Definition drive f l := ResultCheck.drives_b f (Result.P (id l) (ReadZero.page l) (idx l)).
Lemma width_ok m l w : widthb (ResultCheck.cache m) l w=true -> atwidth l w.
Proof. apply ResultCheck.atw_ok. Qed.
Lemma drive_ok m l w e : drive (ResultCheck.cache m) l w e=true -> drives l w e.
Proof. apply ResultCheck.drives_ok. Qed.
Definition properb f w t :=
  loc f (Bus.key t) (Bus.page t) (Bus.index t) (Bus.size t) &&
  match Bus.offset t with
  | None => Bus.size t =? w
  | Some o => (0 <=? o) && (o+w <=? Bus.size t) && (Bus.size t <? 2^32)
  end.
Lemma proper_ok m w t : properb (ResultCheck.cache m) w t=true -> proper w t.
Proof.
  unfold properb,proper,loc. rewrite andb_true_iff. intros [A B].
  split;[exact (ResultCheck.atw_ok _ _ _ A)|].
  destruct (Bus.offset t);rewrite ?andb_true_iff,?Z.leb_le,?Z.ltb_lt,?Z.eqb_eq in B;tauto.
Qed.
Fixpoint packet_b f t :=
  match t with
  | Pin w p => (0 <? w) && properb f w p
  | Lit w x => (0 <=? x) && (x <? 2^w)
  | Cat a b => (0 <? width a) && (0 <? width b) && (width b <? 2^32)
               && packet_b f a && packet_b f b
  end.
Lemma packet_ok m t : packet_b (ResultCheck.cache m) t=true -> valid t.
Proof.
  induction t;cbn [packet_b valid];rewrite ?andb_true_iff,?Z.ltb_lt,?Z.leb_le.
  - intros [A B]. exact (conj A (proper_ok _ _ _ B)).
  - auto.
  - tauto.
Qed.
Definition check_flip f ctl l w links j :=
  let i:=Z.of_nat j in widthb f (links i) 1 &&
  drive f (links i) 1 (VExprCond (test ctl 21)
    (ShiftFlip.pick1 l w (31-i)) (ShiftFlip.pick1 l w i)).
Lemma flip_ok m ctl l w links ns :
  forallb (check_flip (ResultCheck.cache m) ctl l w links) ns=true ->
  ShiftFlip.rows ctl l w links ns.
Proof.
  induction ns;cbn [ShiftFlip.rows forallb];auto.
  unfold check_flip at 1. rewrite !andb_true_iff. intros [[A B] C].
  exact (conj (conj (width_ok _ _ _ A) (drive_ok _ _ _ _ B)) (IHns C)).
Qed.
Definition check f u r p :=
 let ctl:=ctrl u in let x:=out (pa u) in let y:=out (pb u) in
 let low:=field_at x 32 0 16 in
 properb f 1 (ct ctl 1) && properb f 1 (ct ctl 2) && properb f 1 (ct ctl 19) &&
 properb f 1 (ct ctl 20) && properb f 1 (ct ctl 21) &&
 drive f (base p) 32 (VExprCond (test ctl 2) (join 32 16 low low)
   (join 32 16 (op (ExAluAdd.upper r)) low)) && widthb f (base p) 32 &&
 drive f (amount p) 5 (VExprCond (test ctl 1)
   (join 5 4 (RV.lit 1 0) (field_at y 32 0 4)) (field_at y 32 0 5)) && widthb f y 32 &&
 forallb (check_flip f ctl (base p) 32 (before p)) (seq 0 32) &&
 drive f (signbit p) 1 (VExprBinOp VBinLAnd (test ctl 19) (field_at (base p) 32 31 1)) &&
 widthb f (signbit p) 1 &&
 drive f (high p) 32 (VExprCond (test ctl 20) (expr (lo p)) (expr (hi p))) &&
 drive f (shifted p) 64 (VExprBinOp VBinShr (expr (arg p)) (op (amount p))) &&
 packet_b f (arg p) && packet_b f (hi p) && widthb f (shifted p) 64 &&
 forallb (check_flip f ctl (shifted p) 64 (after p)) (seq 0 32).
Lemma sound m u r p : check (ResultCheck.cache m) u r p=true -> ShiftLane.wired u r p.
Proof.
  unfold check,ShiftLane.wired. rewrite !andb_true_iff.
  intros [[[[[[[[[[[[[[[[[A B] C] D] E] F] G] H] I] J] K] L] M] N] O] P] Q] R].
  exact (conj (proper_ok _ _ _ A)
    (conj (proper_ok _ _ _ B)
    (conj (proper_ok _ _ _ C)
    (conj (proper_ok _ _ _ D)
    (conj (proper_ok _ _ _ E)
    (conj (drive_ok _ _ _ _ F)
    (conj (width_ok _ _ _ G)
    (conj (drive_ok _ _ _ _ H)
    (conj (width_ok _ _ _ I)
    (conj (flip_ok _ _ _ _ _ _ J)
    (conj (drive_ok _ _ _ _ K)
    (conj (width_ok _ _ _ L)
    (conj (drive_ok _ _ _ _ M)
    (conj (drive_ok _ _ _ _ N)
    (conj (packet_ok _ _ O)
    (conj (packet_ok _ _ P)
    (conj (width_ok _ _ _ Q)
    (flip_ok _ _ _ _ _ _ R)))))))))))))))))).
Qed.
Definition mask u p :=
  let pages:=List.map ReadZero.page [ctrl u;out (pb u);base p;amount p;signbit p;high p;
    shifted p;before p 0;after p 0] in
  List.map (fun i=>existsb (Nat.eqb i) pages) (seq 0 (S (fold_right Nat.max O pages))).
End ShiftCheck.
