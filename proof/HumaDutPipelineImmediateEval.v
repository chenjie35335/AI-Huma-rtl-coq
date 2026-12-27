From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStatusBits.
From Huma Require Import HumaDutExAluDecode.
From Huma Require Import HumaDutShiftRef HumaDutShiftInput.
Module PipelineImmediateEval.
Import ExAluDecode.
Inductive mode:=Plus|Conj|Disj|Xor|Signed|Unsigned|Shift (c:ShiftRef.kind)|RegCmp (c:bool)|RegShift (c:ShiftRef.kind).
Definition immediate m:=match m with RegCmp _|RegShift _=>false|_=>true end.
Definition func m:=match m with Plus=>0|Conj=>7|Disj=>6|Xor=>4|Signed=>2|Unsigned=>3|RegCmp c=>if c then 2 else 3|Shift c|RegShift c=>ShiftRef.code c end.
Definition adder m:=match m with Plus=>true|_=>false end.
Definition ctrlword m:=match m with Plus=>0|Conj=>2^30|Disj=>2^29|Xor=>2^28|Signed=>2^32|Unsigned=>2^31|RegCmp c=>if c then 2^32 else 2^31|Shift c|RegShift c=>ShiftInput.command c end.
Definition top m v:=match m with RegCmp _=>v=0|Shift c|RegShift c=>v=ShiftRef.top c|_=>True end.
Section Decode.
Variable m:mode.
Definition value_of f :=
  match f with
  | Function3=>Some (func m) | WordForm => Some 0 | Uop => Some 1 | Immediate=>Some (Z.b2z (immediate m)) |Function7=>match m with RegCmp _=>Some 0|Shift c|RegShift c=>Some (ShiftRef.top c)|_=>None end
  |Alternate=>match m with RegCmp _=>Some 0|Shift c|RegShift c=>Some (bitSlice (ShiftRef.top c) 5 6)|_=>None end end.
Definition args st s :=
  word st (id (f3 s)) = func m /\ word st (id (uop s)) = 1 /\
  word st (id (isword s)) = 0 /\ word st (id (immform s)) = Z.b2z (immediate m) /\ top m (word st (id (f7 s))).
Definition combine (both:bool) (x y:option bool) :=
 match x,y with
 | Some a,Some b=>Some (if both then a && b else a || b)
 | Some a,None | None,Some a=>if Bool.eqb a both then None else Some a
 | None,None=>None end.
Fixpoint eval t :=
  match t with
  | Input f => option_map (fun v=>v=?1) (value_of f)
  | Free k => None
  | Eq k f z => option_map (fun v=>v=?z) (value_of f)
  | Neg k e => option_map negb (eval e)
  | Gate k both e g => combine both (eval e) (eval g)
  end.
Fixpoint command t : option Z :=
  match t with
  | Cell e=>option_map Z.b2z (eval e)
  | Join a b=>match command a,command b with Some x,Some y=>Some (parts x y (size a) (size b))|_,_=>None end end.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Variable s:spec.
Hypotheses (W:fields s) (F:args st s).
Local Notation E := (ev d st).
Lemma read f : Select.good d st (width f) (pin s f) (pick st (width f) (port s f)).
Proof. exact (good_tap _ _ H (width f) _ ltac:(destruct f;cbn;lia) (W f)). Qed.
Lemma known f z : value_of f=Some z -> pick st (width f) (port s f)=z.
Proof. destruct F as (X&U&V&B&T). destruct f;intros A;try (inversion A;assumption).
 - unfold value_of in A. destruct m;inversion A;exact T.
 - unfold value_of in A. destruct m;inversion A;unfold top in T;match goal with |- _ = ?v=>change (bitSlice (word st (id (f7 s))) 5 6=v) end;rewrite T;reflexivity. Qed.
Lemma evaluate e : valid s e -> exists b, E (ref s e)=value 1 (Z.b2z b) /\
 forall a,eval e=Some a -> b=a.
Proof.
 induction e;cbn [valid ref eval].
 - intro L. pose proof (read f) as A. rewrite L in A.
   destruct (bool1 _ (proj1 A)) as [b Q]. exists b. split;[rewrite <- Q;exact (proj2 A)|].
   destruct (value_of f) as [v|] eqn:V;[|discriminate].
   pose proof (known _ _ V) as C. rewrite L,Q in C. subst v. destruct b;intros a E0;now inversion E0.
 - intro T. exists (flag st (id k)). split;[exact (tap_bit _ _ H _ _ _ T)|discriminate].
 - intros [Z T].
   pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ T)) as A.
   exists (flag st (id k)). split;[exact A|].
   destruct (value_of f) as [v|] eqn:V;[|discriminate].
   intros a R. inversion R;subst a. destruct (read f) as [B P].
   rewrite (known _ _ V) in B,P.
   apply (ReadRoute.bit_value d st).
   apply (Frame.compute _ _ H _ _ _ _ _ _ T).
   unfold condition. destruct (z =? 0) eqn:D.
   + apply Z.eqb_eq in D. subst z. unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st).
     rewrite P. unfold value_of in V. destruct m;try destruct c;destruct f;inversion V;reflexivity.
   + unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite P.
     change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (v mod 2^(width f) =? z mod 2^(width f))))) =
       value 1 (Z.b2z (v =? z))).
     rewrite (Z.mod_small _ _ B),(Z.mod_small _ _ Z). destruct (v =? z);reflexivity.
 - intros [T D]. destruct (IHe T) as (b & X & Y). exists (negb b). split.
   + apply (Frame.compute _ _ H _ _ _ _ _ _ D).
     unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite X. destruct b;reflexivity.
   + destruct (eval e) as [v|];[|discriminate]. rewrite (Y v eq_refl). intros a N. now inversion N.
 - intros [X [Y D]]. destruct (IHe1 X) as (b & M & P). destruct (IHe2 Y) as (c & N & Q).
   exists (if both then b&&c else b||c). split.
   + apply (Frame.compute _ _ H _ _ _ _ _ _ D).
     unfold ev,binary,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite M,N.
     destruct both,b,c;reflexivity.
   + destruct (eval e1) as [v|],(eval e2) as [w|];try rewrite (P v eq_refl);try rewrite (Q w eq_refl).
     all: destruct both;try destruct v;try destruct w;try destruct b;try destruct c;intros a T;now inversion T.
Qed.
Lemma encoded t : checked s t -> forall v, command t=Some v -> Select.good d st (size t) (emit s t) v.
Proof.
 induction t;cbn [checked emit command size].
 - intros T v A. destruct (evaluate _ T) as (b&X&Y).
   destruct (eval e) as [y|];try discriminate. inversion A;subst v.
   rewrite (Y y eq_refl) in X. split;[destruct y;cbn;lia|exact X].
 - intros (X&Y&A&B) v Z.
   destruct (command t1) as [a|],(command t2) as [b|];try discriminate. inversion Z;subst v.
   split;[apply StatusBits.bound;lia|].
   exact (join_value d st _ _ _ _ _ _ X Y (proj2 (IHt1 A a eq_refl)) (proj2 (IHt2 B b eq_refl))).
Qed.
End Run.
End Decode.
End PipelineImmediateEval.
