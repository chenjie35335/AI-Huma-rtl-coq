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
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExAluSelect
  HumaDutExAluDecode HumaDutExMulWinner.
From Huma Require Import HumaDutExAluDecodeBus HumaDutNpcNextCache.
Module ExAluDecoderCheck.
Import ExAluDecode ExAluDecodeBus.
(* Unsupported syntax is rejected. A successful comparison proves equality
   of the complete AST, including cast widths and operand ordering. *)
Definition eql (x y:VPriLiteral) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition eqop (x y:VBinOp) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition equni (x y:VUniOp) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Fixpoint same (x y:RV.expr) : bool := match x,y with
 | VExprPriLiteral l,VExprPriLiteral r => if eql l r then true else false
 | VExprId i,VExprId j => i =? j
 | VExprPriSelectConstRange a b c,VExprPriSelectConstRange p q r =>
   same a p && same b q && same c r
 | VExprCast a b,VExprCast p q => same a p && same b q
 | VExprUniOp op a,VExprUniOp op' p =>
   if equni op op' then same a p else false
 | VExprBinOp op a b,VExprBinOp op' p q =>
   if eqop op op' then same a p && same b q else false
 | _,_ => false end.
Lemma sound x y : same x y = true -> x=y.
Proof.
 revert y. induction x;cbn [same]; try discriminate;
 destruct y; try discriminate; cbn [same];
 repeat match goal with
 | |- context[if ?e then _ else _] => destruct e;[subst|discriminate]
 end; rewrite ?andb_true_iff,?Z.eqb_eq;intros;f_equal;intuition.
Qed.
Definition check_bit c p e :=
  match NpcNextCache.lookup c p with
  | Some (RV.Eqn k w false None x) => (k =? id p) && (w =? 1) && same x (RV.resize 1 e)
  | _ => false end.
Fixpoint validb c s t :=
  match t with
  | Input f => width f =? 1
  | Free k => NpcNextCache.widthb c k 1
  | Eq k f z => (0<=?z) && (z<?2^(width f)) && check_bit c k (condition s f z)
  | Neg k e => validb c s e && check_bit c k (VExprUniOp VUniNot (ref s e))
  | Gate k both e g => validb c s e && validb c s g && check_bit c k (binary both (ref s e) (ref s g))
  end.
Fixpoint checkedb c s t :=
  match t with
  | Cell e => validb c s e
  | Join a b => (0<?size a) && (0<?size b) && (size b<?2^32) && checkedb c s a && checkedb c s b
  end.
Definition core c q :=
  let s:=inputs q in validb c s (is_add q) && validb c s (add q) &&
   validb c s (other q) && checkedb c s (signals q).
Section Replay.
Variable c : NpcNextCache.db.
Hypothesis C : NpcNextCache.coherent c cells.
Lemma bit_ok p e : check_bit c p e=true -> drives p 1 e.
Proof.
  unfold check_bit, drives. destruct (NpcNextCache.lookup c p) as [[j u [] [a|] x]|] eqn:E;try discriminate.
  rewrite (C _ _ _ E), !andb_true_iff,!Z.eqb_eq.
  intros [[-> ->] H]. rewrite (sound _ _ H). reflexivity.
Qed.
Lemma valid_ok s e : validb c s e=true -> valid s e.
Proof.
  induction e; cbn [validb valid];rewrite ?andb_true_iff,?Z.eqb_eq,?Z.leb_le,?Z.ltb_lt.
  - auto.
  - apply NpcNextCache.width_ok. exact C.
  - intros [H T]. split;[assumption|apply bit_ok;assumption].
  - intros [H T]. split;[auto|apply bit_ok;assumption].
  - intros [[H K] T]. split;[auto|]. split;[auto|apply bit_ok;assumption].
Qed.
Lemma checked_ok s t : checkedb c s t=true -> checked s t.
Proof.
  induction t;cbn [checkedb checked];[apply valid_ok|].
  rewrite !andb_true_iff,!Z.ltb_lt. tauto.
Qed.
End Replay.
Lemma connected_ok mask u a q :
  let s:=inputs q in
  fields s ->
  core (NpcNextCache.cache mask cells) q=true ->
  size (signals q)=36 /\ drives a 1 (VExprCond (ref s (is_add q)) (ref s (add q)) (ref s (other q))) /\
  atwidth (ExAluLogic.ctrl u) 36 /\ drives (ExAluLogic.ctrl u) 36
   (VExprCond (ref s (is_add q)) (emit s (signals q)) (RV.lit 36 0)) /\
  ExAluLogic.sel (ExAluLogic.pb u) = immform s ->
  connected u a q.
Proof.
  cbv zeta. unfold core. rewrite !andb_true_iff.
  intros F [[[I A] O] B] T. pose proof (NpcNextCache.cache_ok mask cells) as C.
  exact (conj F (conj (valid_ok _ C _ _ I) (conj (valid_ok _ C _ _ A)
    (conj (valid_ok _ C _ _ O) (conj (checked_ok _ C _ _ B) T))))).
Qed.
End ExAluDecoderCheck.
