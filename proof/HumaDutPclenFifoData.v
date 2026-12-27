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
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
Module PclenFifoData.
(* Reify the generated, irregular 9208-bit concatenation. The RVC field
   is contained in the 9-bit zero literal in each of the eight copies. *)
Definition taps := [
  Tap 160399 617 None 105 690;
  Tap 172939 846 None 310 114;
  Tap 277114 1 None 125 8;
  Tap 277116 2 None 125 9;
  Tap 277148 1 None 125 6;
  Tap 277150 2 None 125 7;
  Tap 277188 1 None 125 4;
  Tap 277190 2 None 125 5;
  Tap 277196 1 None 125 2;
  Tap 277198 2 None 125 3;
  Tap 277230 1 None 125 0;
  Tap 277232 2 None 125 1;
  Tap 277271 1 None 124 470;
  Tap 277273 2 None 124 471;
  Tap 277280 1 None 124 468;
  Tap 277282 2 None 124 469;
  Tap 277319 1 None 124 466;
  Tap 277321 2 None 124 467;
  Tap 277363 32 None 359 174;
  Tap 277446 1 None 318 851;
  Tap 277449 1 None 318 852;
  Tap 277452 1 None 318 853;
  Tap 277455 1 None 318 854;
  Tap 277458 1 None 318 855;
  Tap 277461 1 None 318 856;
  Tap 277464 1 None 318 857;
  Tap 277467 1 None 318 858].
Definition lookup k := match find (fun t => Bus.key t =? k) taps with
  | Some t => t | None => Tap k 0 None 0 0 end.
Definition number (e:RV.expr) := match e with
  | VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex _ v))) => v
  | _ => 0 end.
Fixpoint reify (e:RV.expr) : ArbBus.bus :=
  match e with
  | VExprId k => Wire (Bus.size (lookup k)) (lookup k)
  | VExprPriSelectConstRange (VExprId k) a b =>
      let t := lookup k in Wire (number a-number b+1)
        (Tap k (Bus.size t) (Some (number b)) (Bus.page t) (Bus.index t))
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r =>
    Cat (reify l) (reify r)
  | _ => Zero 9 end.
Definition data := Eval vm_compute in
  match row_at cells 360 178 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinBOr
      (VExprBinOp VBinBAnd _ e) _)) _)) => reify e
  | _ => Zero 0 end.
Lemma size_data : width data = 9208.
Proof. reflexivity. Qed.
Definition src q := Tap (268328+q) 1151 None 871 (1065+Z.to_nat q).
Definition ofs q := (7-q)*1151.
Definition regs := Cat (Cat (Cat (Wire 1151 (src 0)) (Wire 1151 (src 1)))
  (Cat (Wire 1151 (src 2)) (Wire 1151 (src 3))))
  (Cat (Cat (Wire 1151 (src 4)) (Wire 1151 (src 5)))
  (Cat (Wire 1151 (src 6)) (Wire 1151 (src 7)))).
Definition mux := VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (node 173324) (expr data))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node 173324)) (expr regs)).
Lemma circuit : row_at cells 360 178 = Some (assignment 173325 9208 mux).
Proof. vm_compute. reflexivity. Qed.
Lemma reg_valid : ArbBus.valid regs.
Proof. vm_compute;repeat constructor;discriminate. Qed.
(* Do not decode the same shared combinational pages for all 8 copies. *)
Definition cache :=
  let b105 := bank 105 in
  let b124 := bank 124 in
  let b125 := bank 125 in
  let b310 := bank 310 in
  let b318 := bank 318 in
  let b359 := bank 359 in
  fun p n => nth_error (
    if Z.of_nat p =? 105 then b105 else
    if Z.of_nat p =? 124 then b124 else
    if Z.of_nat p =? 125 then b125 else
    if Z.of_nat p =? 310 then b310 else
    if Z.of_nat p =? 318 then b318 else
    if Z.of_nat p =? 359 then b359 else
    bank p) n.
Lemma cached p n : cache p n = row_at cells p n.
Proof.
  unfold cache. enough (forall p, nth_error (bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;lia end);apply T|]
    end. apply T. }
  clear p. intro p. unfold bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.

Fixpoint well (f:nat->nat->option RV.equation) b : Prop :=
  match b with
  | Zero n => 0<n
  | Wire n t => 0<n /\
    (match f (Bus.page t) (Bus.index t) with
     | Some (RV.Eqn j u _ None _) => j=Bus.key t /\ u=Bus.size t
     | _ => False end) /\
    match offset t with
    | None => Bus.size t=n
    | Some x => 0<=x /\ x+n<=Bus.size t /\ Bus.size t<2^32 end
  | Cat l r => well f l /\ well f r /\ 0<width l /\ 0<width r<2^32 end.
Lemma cached_valid b : well cache b -> ArbBus.valid b.
Proof.
  induction b as [n|n t|l X r Y];cbn [well ArbBus.valid].
  - auto.
  - rewrite cached. exact (fun x => x).
  - intros (L&R&W&N). exact (conj (X L) (conj (Y R) (conj W N))).
Qed.
Lemma data_valid : ArbBus.valid data.
Proof. apply cached_valid. vm_compute;repeat constructor;discriminate. Qed.
End PclenFifoData.
