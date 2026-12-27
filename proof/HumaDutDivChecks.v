From Coq Require Import List ZArith Bool.
From Pfv Require Import Lib.Lib Lang.Syntax.
From HumaDut Require Import HumaRTLIL.
From Huma Require Import HumaDutUnique.
Import ListNotations.
Module DivChecks.
Fixpoint checks (t:Unique.trie) (x:RV.expr) : bool :=
  match x with
  | VExprId (Zpos k) => Unique.mem k t
  | VExprPriLiteral _ => true
  | VExprPriSelect a b | VExprCast a b | VExprBinOp _ a b =>
      checks t a && checks t b
  | VExprPriSelectConstRange a b c | VExprCond a b c =>
      checks t a && checks t b && checks t c
  | VExprUniOp _ a | VExprSystemTfCall _ [a] => checks t a
  | _ => false
  end.
End DivChecks.
