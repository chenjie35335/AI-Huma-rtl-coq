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
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutCapture.
From Huma Require Import HumaDutResultCheck.
Module PtwDrobCheck.
Definition lookup_fn := nat -> nat -> option RV.equation.
Definition decode ps (p:nat) := match nth_error ps p with
  | Some page => match RV.decode page with Some rs => rs | None => [] end
  | None => [] end.
(* Resolve pages by position, sharing each decode for all lookups. The
   selected pages are an optimization only. Even an unsorted page list
   leaves the result unchanged, since missed pages use [row_at]. *)
Fixpoint page_mask (base:nat) (ps:list nat) : list bool :=
  match ps with
  | [] => []
  | p::rest => List.repeat false (p-base)%nat ++ true::page_mask (S p) rest
  end.
Definition cache pages ps : lookup_fn :=
  let decoded := ResultCheck.decode (page_mask O ps) pages in
  fun p n => match nth_error decoded p with
             | Some (Some xs) => nth_error xs n | _ => row_at pages p n end.
Lemma cache_ok pages ps p n : cache pages ps p n = row_at pages p n.
Proof.
  unfold cache. destruct (nth_error (ResultCheck.decode _ _) p) as [[xs|]|] eqn:E;
    try reflexivity.
  destruct (ResultCheck.agrees _ _ _ _ E) as (s & A & B).
  unfold row_at. now rewrite A,B.
Qed.
Definition opb (x y:VBinOp) : bool :=
 match x,y with
 | VBinBAnd,VBinBAnd | VBinBOr,VBinBOr | VBinShl,VBinShl
 | VBinEq,VBinEq | VBinLAnd,VBinLAnd => true
 | _,_ => false end.
Lemma op_ok x y : opb x y = true -> x=y.
Proof. destruct x;try discriminate;destruct y;try discriminate;reflexivity. Qed.
Fixpoint same (x y:RV.expr) : bool :=
 match x,y with
 | VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex (Some n) v))),
   VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex (Some m) u))) =>
     (n =? m) && (v =? u)
 | VExprId a,VExprId b => a =? b
 | VExprPriSelectConstRange a b c,VExprPriSelectConstRange u v w
 | VExprCond a b c,VExprCond u v w => same a u && same b v && same c w
 | VExprCast a b,VExprCast u v => same a u && same b v
 | VExprUniOp VUniOr a,VExprUniOp VUniOr b => same a b
 | VExprBinOp op a b,VExprBinOp op' u v => opb op op' && same a u && same b v
 | _,_ => false end.
Lemma same_ok x y : same x y = true -> x=y.
Proof.
 revert x y. fix IH 1. intros x y. destruct x;cbn [same];try discriminate;
 destruct y;try discriminate;intro H.
 all: repeat match type of H with context[match ?a with _ => _ end] => destruct a; try discriminate end.
 all: repeat rewrite andb_true_iff in H;repeat rewrite Z.eqb_eq in H;
   repeat match goal with K:_ /\ _ |- _ => destruct K end;
   f_equal;try first [assumption|apply op_ok;assumption|apply IH;assumption]. now subst.
Qed.
Definition widthb f p n :=
 match f (ReadZero.page p) (idx p) with
 | Some (RV.Eqn j u _ None _) => (j =? id p) && (u =? n)
 | _ => false end.
Definition lineb f p n b x :=
 match f (ReadZero.page p) (idx p) with
 | Some (RV.Eqn j u c None y) =>
     (j =? id p) && (u =? n) && Bool.eqb c b && same y (RV.resize n x)
 | _ => false end.
Lemma line_ok f p n b x : lineb f p n b x = true ->
 f (ReadZero.page p) (idx p) = Some (RV.Eqn (id p) n b None (RV.resize n x)).
Proof.
 unfold lineb. destruct (f _ _) as [[j u c [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq,Bool.eqb_true_iff. intros [[[-> ->] ->] Y].
 now rewrite (same_ok _ _ Y).
Qed.
Definition cell := row_at cells.
Definition ext := row_at inputs.
Definition inputb (g:lookup_fn) l :=
 match g (ReadZero.page l) (idx l) with
 | Some (RV.Eqn j _ _ None _) => j =? id l
 | _ => false end.
Lemma input_ok l : inputb ext l = true -> input_at (id l) (ReadZero.page l) (idx l).
Proof.
 unfold inputb,ext,input_at. destruct (row_at _ _ _) as [[j u _ [a|] _]|];try discriminate.
 apply Z.eqb_eq.
Qed.
Lemma size_ok l w : widthb cell l w = true -> atwidth l w.
Proof.
 unfold widthb,cell,atwidth,located. destruct (row_at _ _ _) as [[j u _ [a|] _]|];try discriminate.
 now rewrite andb_true_iff,!Z.eqb_eq.
Qed.
Record stage := Stage {outp:link; branch:link; enable:link; filler:link; data:link}.
Record entry := Entry {regq:link; erase:link; din:link; chain:list stage}.
Definition head k xs:=match xs with []=>k | h::_=>outp h end.
Fixpoint checks f g k r xs :=
 match xs with
 | []=>widthb f k 130
 | s::ss=>
   widthb f (enable s) 1 && widthb f (data s) 130 && inputb g (filler s) &&
   lineb f (branch s) 130 false (VExprCond (op (enable s)) (op (data s)) (op (head k ss))) &&
   lineb f (outp s) 130 false (VExprCond (op r) (op (filler s)) (op (branch s))) &&
   checks f g k r ss end.
Definition check f g e :=
 widthb f (erase e) 1 &&
 lineb f (regq e) 130 true (op (din e)) &&
 lineb f (din e) 130 false (VExprCond (op (erase e)) (RV.lit 130 0) (op (head (regq e) (chain e)))) &&
 checks f g (regq e) (erase e) (chain e).
Lemma restore ps qs e : check (cache cells ps) (cache inputs qs) e = check cell ext e.
Proof.
 unfold check. assert (E : forall xs, checks (cache cells ps) (cache inputs qs) (regq e) (erase e) xs =
    checks cell ext (regq e) (erase e) xs).
 { induction xs as [|s ss X];cbn [checks];[|rewrite X];unfold widthb,inputb,lineb,cell,ext; now rewrite !cache_ok. }
 rewrite E. unfold widthb,lineb,cell. now rewrite !cache_ok.
Qed.
End PtwDrobCheck.
