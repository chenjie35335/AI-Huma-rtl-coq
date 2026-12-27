From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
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
Import Bus Select ReadZero.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutExMulMask.
Import ReadZero.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReadRoute HumaDutReclaim.

From Huma Require Import HumaDutNpcDeepJalIbFire.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry HumaDutRobFlags HumaDutWbRobReflect.
Import NpcDeepJalIbFire NpcDeepJalIbEntry WbRobReflect.
Module NpcDeepJalIbMux.
Record cell:=Cell { cmp:link; hit:link; arg:link; acc:link }.
Definition nilcell:=Cell (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0).
Definition top r:=acc (hd nilcell r).
Definition gatebit i:=Tap 108065 8 (Some (Z.of_nat i)) 360 182.
Definition active st c:=flag st (id (hit c)).
Definition verify f i c :=
 shape_b f (cmp c) 1 &&
 drives_b f (hit c) 1 (VExprBinOp VBinLAnd (tap_expr 1 (gatebit i)) (op (cmp c))) &&
 drives_b f (arg c) 43 (VExprBinOp VBinBAnd (expr (field (Z.of_nat i))) (expand43 (op (hit c)))).
Fixpoint check f r :=
 match r with
 | [] => false
 | c::xs => verify f (List.length xs) c &&
    match xs with
    | []=> id (acc c)=?id (arg c)
    | _=> drives_b f (acc c) 43 (VExprBinOp VBinBOr (op (top xs)) (op (arg c))) && check f xs
    end
 end.
Lemma eqn ps l w e : drives_b (WbRobMask.cache ps) l w e=true -> drives l w e.
Proof.
 intro X. pose proof (drives_ok _ _ _ _ X) as R. unfold WbRobMask.eqn_at in R.
 rewrite WbRobMask.cache_ok in R. exact R.
Qed.
Lemma dimension ps l w : shape_b (WbRobMask.cache ps) l w=true -> atwidth l w.
Proof.
 intro X. pose proof (shape_ok _ _ _ X) as R. unfold WbRobMask.shape in R.
 rewrite WbRobMask.cache_ok in R. exact R.
Qed.
Fixpoint value_of st (r:list cell):=
 match r with
 | []=>0
 | c::xs=>Z.lor (value_of st xs)
     (if active st c then entry st (Z.of_nat (List.length xs)) else 0)
 end.
Fixpoint chosen st (r:list cell):list Z :=
 match r with
 | []=>[]
 | c::xs=>if active st c then Z.of_nat (List.length xs)::chosen st xs else chosen st xs
 end.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Variable ps:list nat.
Let f:=WbRobMask.cache ps.
Lemma control i c : (i<8)%nat -> verify f i c=true ->
 PhysicalGuard.read d st (id (hit c)) (fire st (Z.of_nat i) && flag st (id (cmp c))).
Proof.
 unfold verify. rewrite !andb_true_iff. intros I [[A B] _].
 pose proof (tap_bit _ _ H _ _ _ (dimension _ _ _ A)) as Y.
 pose proof (RobFlags.bit_at _ _ H (gatebit i) ltac:(unfold gatebit;split;[vm_compute;auto|cbn;repeat split;lia])) as X.
 change (ev d st (tap_expr 1 (gatebit i))=value 1 (Z.b2z (bitSlice (word st 108065) (Z.of_nat i) (Z.of_nat i+1)=?1))) in X.
 rewrite Reclaim.extract in X by lia.
 change (ev d st (op (cmp c))=value 1 (Z.b2z (flag st (id (cmp c))))) in Y.
 apply (compute _ _ H _ _ _ _ _ _ (eqn _ _ _ _ B)).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite X,Y.
 unfold fire. destruct (Z.testbit _ _),(flag _ _);reflexivity.
Qed.
Lemma masked i c : (i<8)%nat -> verify f i c=true ->
 good d st 43 (op (arg c)) (if active st c then entry st (Z.of_nat i) else 0).
Proof.
 intros I V. pose proof (control _ _ I V) as B. unfold active.
 rewrite (ReadRoute.bit_value _ _ _ _ B). unfold verify in V. apply andb_true_iff in V as [_ D].
 exact (ExMulMask.masked _ _ H 43 expand43 _ (field (Z.of_nat i)) (op (hit c)) _
   ltac:(lia) (expansion _ _) (conj eq_refl (conj (fields (Z.of_nat i) ltac:(lia)) (eqn _ _ _ _ D))) B).
Qed.
Lemma data r : (List.length r<=8)%nat -> check f r=true ->
 good d st 43 (op (top r)) (value_of st r).
Proof.
 induction r as [|c xs IH];[intros _ V;discriminate|].
 cbn [check List.length value_of]. intros I V. apply andb_true_iff in V as [A B].
 pose proof (masked (List.length xs) c ltac:(lia) A) as X.
 destruct xs as [|y ys].
 - apply Z.eqb_eq in B. unfold top,op. cbn [hd value_of]. rewrite B,Z.lor_0_l. exact X.
 - apply andb_true_iff in B as [D E].
   exact (wiring _ _ H _ _ _ _ _ _ (eqn _ _ _ _ D) ltac:(lia)
      (set_bits _ _ 43 ltac:(lia) _ _ _ _ (IH ltac:(lia) E) X)).
Qed.
End Net.
End NpcDeepJalIbMux.
