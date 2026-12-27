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

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutArbBus HumaDutExLoadMux.
Module PipelineL1Bus.
Import StqWrite.
Inductive bus := Lit (w v:Z) | Wire (w:Z) (t:tap) | Cat (l r:bus) | Sel (k c:link) (x y:bus).
Fixpoint width b:=match b with
 | Lit w _ | Wire w _=>w | Cat l r=>width l+width r | Sel _ _ x _=>width x end.
Fixpoint expr b:=match b with
 | Lit w v=>RV.lit w v | Wire w t=>tap_expr w t
 | Cat l r=>join (width l+width r) (width r) (expr l) (expr r)
 | Sel k _ _ _=>op k end.
Fixpoint val st b:=match b with
 | Lit _ v=>v | Wire w t=>pick st w t | Cat l r=>parts (val st l) (val st r) (width l) (width r)
 | Sel _ c x y=>if flag st (id c) then val st x else val st y end.
Fixpoint checked b:=match b with
 | Lit w v=>0<w /\ 0<=v<2^w
 | Wire w t=>0<w /\ proper w t
 | Cat l r=>checked l /\ checked r /\ 0<width l /\ 0<width r<2^32
 | Sel k c x y=>checked x /\ checked y /\ 0<width x /\ width y=width x /\ atwidth c 1 /\
     drives k (width x) (VExprCond (op c) (expr x) (expr y)) end.
Lemma eval d st b:observed d st -> checked b -> Select.good d st (width b) (expr b) (val st b).
Proof.
 intros H. induction b as [w v|w t|l L r R|k c x X y Y];cbn [width expr val checked].
 - intros [W B]. split;[exact B|reflexivity].
 - intros [W B]. exact (good_tap _ _ H _ _ W B).
 - intros (A&B&W&N). split;[apply ArbBus.range;lia|].
   exact (join_value _ _ _ _ _ _ _ _ W N (proj2 (L A)) (proj2 (R B))).
 - intros (A&B&W&N&C&D). specialize (Y B). rewrite N in Y.
   exact (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ D W (tap_bit _ _ H _ _ _ C) (X A) Y).
Qed.
Fixpoint field b i n: option (State->Z):=
 match b with
 | Lit w v=>Some (fun _=>cut v i n)
 | Wire w t=>if (i=?0)&&(w=?n) then Some (fun st=>pick st n t) else None
 | Cat l r=>if i+n<=?width r then field r i n else if width r<=?i then field l (i-width r) n else None
 | Sel k c x y=>match field x i n,field y i n with
   | Some a,Some b=>Some (fun st=>if flag st (id c) then a st else b st)
   | _,_=>None end
 end.
Lemma slice d st b i n f: observed d st -> checked b -> 0<=i -> 0<n -> i+n<=width b ->
 field b i n=Some f -> cut (val st b) i n=f st.
Proof.
 intro H. revert i f. induction b as [w v|w t|l L r R|k c x X y Y];intros i f V I N W F;
 cbn [width val checked field] in *.
 - injection F as <-. reflexivity.
 - destruct (_ && _) eqn:B;[|discriminate]. injection F as <-.
   apply andb_true_iff in B as [U E]. apply Z.eqb_eq in U,E. subst i w.
   rewrite cut_zero by lia. apply Z.mod_small. exact (proj1 (good_tap _ _ H _ _ N (proj2 V))).
 - destruct V as (A&B&C&D). destruct (i+n<=?width r) eqn:E.
   + apply Z.leb_le in E. rewrite cut_split by lia. rewrite (proj2 (Z.ltb_lt i (width r)) ltac:(lia)). exact (R i f B I N E F).
   + destruct (width r<=?i) eqn:T;[|discriminate]. apply Z.leb_le in T.
     rewrite cut_split by lia. rewrite (proj2 (Z.ltb_ge _ _) T). apply L;auto;lia.
 - destruct V as (A&B&C&D&_). destruct (field x i n) as [a|] eqn:E;[|discriminate].
   destruct (field y i n) as [b|] eqn:J;[|discriminate]. injection F as <-.
   destruct (flag _ _);[exact (X i a A I N W E)|exact (Y i b B I N ltac:(lia) J)].
Qed.
Lemma value_at d st k c x y: observed d st -> checked (Sel k c x y) ->
 word st (id k)=val st (Sel k c x y).
Proof.
 intros H B. pose proof (proj2 (eval _ _ _ H B)) as D. destruct B as (_&_&_&_&_&A).
 exact (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ A) D).
Qed.
End PipelineL1Bus.
