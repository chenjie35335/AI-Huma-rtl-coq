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
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
(* The actual MExtension multiplexers from CheckerWithAction.sv, lines
   5171-5174, 5277, 5380-5381, 5484, in the joined generated netlist. *)
From Stdlib Require Import FSets.FMapPositive.
From Huma Require Import HumaDutStqWrite HumaDutExDivStep.
From Huma Require Import HumaDutExDivZero.
Module ExDivShape.
Import ExDivZero ArbBus.
Definition literal (e:RV.expr) :=
 match e with
 | VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex (Some w) z)))=>Some (w,z)
 | _=>None end.
Definition number e := match literal e with Some (_,z)=>z|_=>0 end.
Definition op_eq a b :=
 match a,b with
 | VBinBOr,VBinBOr | VBinBAnd,VBinBAnd | VBinShl,VBinShl=>true
 | _,_=>false end.
Fixpoint same (a b:RV.expr) : bool :=
 match a,b with
 | VExprId x,VExprId y=>x=?y
 | VExprPriSelectConstRange s t u,VExprPriSelectConstRange x y z
 | VExprCond s t u,VExprCond x y z=>same s x && same t y && same u z
 | VExprCast x y,VExprCast s t=>same x s && same y t
 | VExprBinOp o x y,VExprBinOp p s t=>op_eq o p && same x s && same y t
 | _,_=> match literal a,literal b with Some (w,x),Some (n,y)=>(w=?n)&&(x=?y)|_,_=>false end
 end.
Lemma op_eq_ok a b : op_eq a b=true -> a=b.
Proof. destruct a,b;try discriminate;reflexivity. Qed.
Lemma lit_ok e w v : literal e=Some(w,v) -> e=RV.lit w v.
Proof.
 unfold literal. repeat match goal with
 | |- context [match ?x with _ => _ end]=>destruct x;try discriminate
 end. intro H. injection H as -> ->. reflexivity.
Qed.
Lemma same_ok a b : same a b=true -> a=b.
Proof.
 revert a b. fix IH 1. intros a b.
 destruct a;destruct b;cbn [same];try discriminate.
 all: try match goal with
 | |- context [literal ?x] => destruct (literal x) as [[w v]|] eqn:X;try discriminate;
   match goal with
   | |- context [literal ?y] =>destruct (literal y) as [[n z]|] eqn:Y;try discriminate;
      rewrite andb_true_iff,!Z.eqb_eq;intros [<- <-];rewrite (lit_ok _ _ _ X),(lit_ok _ _ _ Y);reflexivity
   end
 end.
 all: rewrite ?andb_true_iff,?Z.eqb_eq;intro E;repeat match goal with H:_ /\ _ |- _=>destruct H end;
   f_equal; first [assumption|apply op_eq_ok;assumption|apply IH;assumption].
Qed.
Definition refpin m k o :=
 match get m k with
 | Some (p,n,e)=>Tap k (RV.width e) o p n
 | None=>Tap k 0 o 0 0 end.
Fixpoint parse m (e:RV.expr) : bus :=
 match e with
 | VExprId k=>let t:=refpin m k None in Wire (size t) t
 | VExprPriSelectConstRange (VExprId k) hi lo=>
    Wire (number hi-number lo+1) (refpin m k (Some (number lo)))
 | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ x) _) y=>Cat (parse m x) (parse m y)
 | _=>match literal e with Some (w,_)=>Zero w|_=>Zero 0 end
 end.
Inductive model :=
 | Gate (both:bool) (l r:bus)
 | Switch (g:Z) (l r:bus)
 | Copy (x:bus).
Definition source m (e:RV.expr) :=
 match e with
 | VExprBinOp VBinBAnd (VExprCast _ inner) _ =>
   match inner with
   | VExprBinOp VBinBOr l r=>Gate false (parse m l) (parse m r)
   | VExprBinOp VBinBAnd l r=>Gate true (parse m l) (parse m r)
   | VExprCond (VExprId g) l r=>Switch g (parse m l) (parse m r)
   | _=>Copy (parse m inner) end
 | _=>Copy (Zero 0) end.
Definition render a := match a with
 | Gate b l r=>VExprBinOp (if b then VBinBAnd else VBinBOr) (expr l) (expr r)
 | Switch k l r=>VExprCond (node k) (expr l) (expr r)
 | Copy x=>expr x end.
Definition match_wire m w a := ok m a && (width a=?w).
Definition check m f reset w i a :=
 match a with
 | Gate b l r=>match_wire m w l && match_wire m w r && clear f l i && (b || clear f r i)
 | Switch g l r=>match_wire m w l && match_wire m w r &&
   ((g=?2) || well m 1 (refpin m g None)) &&
   ((reset && (g=?2)) || clear f l i) && clear f r i
 | Copy x=>match_wire m w x && clear f x i end.
Definition certified m f reset isff k i :=
 match get m k with
 | Some (_,_,RV.Eqn _ w clk None rhs)=>
  let a:=source m rhs in
  Bool.eqb clk isff && (0<=?i) && (i<?w) && check m f reset w i a &&
  same rhs (RV.resize w (render a))
 | _=>false end.
Definition seed f (a:Z*Z) := add f (fst a) (snd a).
Fixpoint loop m r f xs :=
 match xs with
 | []=>true
 | a::t=> certified m f r false (fst a) (snd a) && loop m r (seed f a) t
 end.
Definition batch m ff init r xs :=
 let f:=fold_left seed xs init in
 loop m r init xs && forallb (fun a=>certified m f r true (fst a) (snd a)) ff.
Definition verify_all m ff rst comb :=
 let s:=fold_left seed ff blank in
 batch m ff blank true rst && batch m ff s false comb && has s 236718 0 && has s 236834 0.
End ExDivShape.
