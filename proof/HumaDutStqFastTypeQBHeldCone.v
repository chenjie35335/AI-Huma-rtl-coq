From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutResetPropagate HumaDutExAluTree HumaDutReadZero HumaDutExMulMask HumaDutSelect HumaDutPack HumaDutExAluLogic HumaDutExMulWinner .
Module StqFastTypeQBHeldCone.
Import Frame NativeStore Bus ExDivZero Unique ResetZero ReadZero LoadLogic.

(* Feed-forward combinational logic.  The bitmap contains the signals
   known to be equal at the beginning and end of a stall. *)
Fixpoint closed (m:store) (t:trie) (e:RV.expr) : bool :=
 match e with
 | VExprPriLiteral _ => match ExDivShape.literal e with Some _=>true|_=>false end
 | VExprId k=> match get m k with Some (_,_,RV.Eqn _ _ _ None _)=>marked t k|_=>false end
 | VExprUniOp _ a => closed m t a
 | VExprSystemTfCall VSystemTfSigned [a] => closed m t a
 | VExprBinOp _ a b | VExprCast a b => closed m t a && closed m t b
 | VExprPriSelectConstRange a b c | VExprCond a b c =>
     closed m t a && closed m t b && closed m t c
 | _=>false end.
Definition test m t k := match get m k with
 | Some (_,_,RV.Eqn _ _ false None x) => closed m t x | _=>false end.
Fixpoint run m t ks := match ks with
 | []=>true
 | k::xs=>test m t k && run m (mark t k) xs end.
Definition agree st after t:=forall k, marked t k=true -> word after k=word st k.
Lemma empty st after : agree st after Leaf.
Proof.
 intros [|j|] A;try discriminate. assert (X:forall i,mem i Leaf=false) by (intro i;induction i;cbn;auto).
 change (mem j Leaf=true) in A. rewrite X in A. discriminate.
Qed.
Lemma more st after t k : agree st after t -> word after k=word st k -> agree st after (mark t k).
Proof.
 intros F V. destruct k as [|k|];try exact F. intros [|j|] A;try discriminate.
 destruct (InitialBoot.prior k j t A) as [->|Y];[exact V|exact (F (Zpos j) Y)].
Qed.
Lemma prepend st after t ks : agree st after t -> (forall k,In k ks -> word after k=word st k) ->
 agree st after (fold_left mark ks t).
Proof.
 revert t. induction ks as [|k ks IH];intros t Q Y;[exact Q|].
 exact (IH _ (more _ _ _ _ Q (Y k (or_introl eq_refl))) (fun k A=>Y k (or_intror A))).
Qed.
Section Circuit.
Variables (d st e after:State) (m:store).
Hypotheses (H:observed d st) (J:observed e after) (C:consistent m).
Lemma eval t : agree st after t -> forall x, closed m t x=true ->
 exists z,ev d st x=Sret (HMapBits z) /\ ev e after x=Sret (HMapBits z).
Proof.
 intro F. fix IH 1. intros x E.
 destruct x as [lit|k| |a b|a b c| | | | | |f xs|a b|op a| |op a b|a b c|];
   cbn [closed] in E;try discriminate.
 - destruct (ExDivShape.literal _) as [[w y]|] eqn:L;[|discriminate].
   rewrite (ExDivShape.lit_ok _ _ _ L). exists (Build_SZ y w false). split;reflexivity.
 - destruct (get m k) as [[[i n] [j w clk [a|] x]]|] eqn:V;try discriminate.
   destruct (C _ _ _ _ V) as [Row Eq]. cbn [RV.lhs] in Eq. subst j.
   assert (T:located i n k w) by (unfold located;rewrite Row;auto).
   exists (Build_SZ (word st k) w false). split.
   + exact (proj2 (PhysicalPc.get _ _ H _ _ _ _ T)).
   + rewrite <- (F _ E). exact (proj2 (PhysicalPc.get _ _ J _ _ _ _ T)).
 - rewrite !andb_true_iff in E. destruct E as [[A B] D].
   destruct (IH _ A) as [u [X Y]]. destruct (IH _ B) as [v [P Q]]. destruct (IH _ D) as [w [R S]].
   unfold ev in *. cbn [evalExpr]. rewrite X,Y,P,Q,R,S. exists (szRange u (szNorm v) (szNorm w)). split;reflexivity.
 - destruct f;destruct xs as [|a [|b xs]];try discriminate.
   destruct (IH _ E) as [u [X Y]]. unfold ev in *. cbn [evalExpr]. rewrite X,Y.
   eexists;split;reflexivity.
 - apply andb_true_iff in E as [A B].
   destruct (IH _ A) as [u [X Y]]. destruct (IH _ B) as [v [P Q]].
   unfold ev in *. cbn [evalExpr]. rewrite X,Y,P,Q. exists (szCastV u v). split;reflexivity.
 - destruct (IH _ E) as [u [X Y]]. unfold ev in *. cbn [evalExpr]. rewrite X,Y.
   exists (uniOpFunc op u). split;reflexivity.
 - apply andb_true_iff in E as [A B].
   destruct (IH _ A) as [u [X Y]]. destruct (IH _ B) as [v [P Q]].
   unfold ev in *. cbn [evalExpr]. rewrite X,Y,P,Q. exists (binOpFunc op u v). split;reflexivity.
 - rewrite !andb_true_iff in E. destruct E as [[A B] D].
   destruct (IH _ A) as [u [X Y]]. destruct (IH _ B) as [v [P Q]]. destruct (IH _ D) as [w [R S]].
   unfold ev in *. cbn [evalExpr]. rewrite X,Y,P,Q,R,S. exists (if szIsZero u then w else v).
   split;change ((Sret (if szIsZero u then HMapBits w else HMapBits v):trsOk State)=Sret (HMapBits (if szIsZero u then w else v)));destruct (szIsZero u);reflexivity.
Qed.
Lemma one t k : agree st after t -> test m t k=true -> word after k=word st k.
Proof.
 intros F. unfold test.
 destruct (get m k) as [[[i n] [j w [|] [a|] x]]|] eqn:V;try discriminate.
 destruct (C _ _ _ _ V) as [Row Eq]. cbn [RV.lhs] in Eq. subst j.
 intro E. destruct (eval t F _ E) as [z [P Q]].
 pose proof (NS.driver_value _ _ _ _ _ _ _ (Frame.drive _ _ H) Row eq_refl
      (proj1 (Frame.lookup _ _ H _ _ _ Row)) P) as A.
 pose proof (NS.driver_value _ _ _ _ _ _ _ (Frame.drive _ _ J) Row eq_refl
      (proj1 (Frame.lookup _ _ J _ _ _ Row)) Q) as B.
 cbn [RV.lhs] in A,B. unfold word. rewrite A,B. reflexivity.
Qed.
Lemma sweep xs t:agree st after t -> run m t xs=true -> agree st after (fold_left mark xs t).
Proof.
 revert t. induction xs as [|k xs IH];intros t F A;[exact F|].
 apply andb_true_iff in A as [P Q]. exact (IH _ (more _ _ _ _ F (one _ _ F P)) Q).
Qed.
End Circuit.

End StqFastTypeQBHeldCone.
