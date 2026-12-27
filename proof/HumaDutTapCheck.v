From Stdlib Require Import List ZArith Bool.
From Huma Require Import HumaDutBus HumaDutArbBus.
Module TapCheck.
Definition eqtap (x y:Bus.tap) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition placed b j w t :=
  match ArbBus.field b j w with
  | Some (Some x) => if eqtap x t then true else false
  | _ => false
  end.
Lemma placement b j w t :
  placed b j w t=true -> ArbBus.field b j w=Some (Some t).
Proof.
  unfold placed. destruct (ArbBus.field b j w) as [[x|]|];try discriminate.
  destruct (eqtap x t);[now subst|discriminate].
Qed.
End TapCheck.
