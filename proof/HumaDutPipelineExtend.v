From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutExistence HumaDutContinuation HumaDutEnvironment
 HumaDutInput HumaDutSlots HumaDutPriority HumaDutEdgeRetire HumaDutStqFastTypeQNoA
 HumaDutStqFastTypeAmoCause HumaDutContNextGate.
Module PipelineExtend.
Definition select (st:State) i :=
 HMapStr ((20,HMapBits (Build_SZ (Z.of_nat i) 3 false))::
   match st with HMapStr xs=>xs|_=>[] end).
Lemma kept st i k:k<>20 -> sfind k (select st i)=sfind k st.
Proof.
 intro B. unfold sfind. destruct st; cbn [select hfind hmove haccessO haccessV];
 destruct (@vid_eqb RV.ids RV.ops k 20) eqn:Y;try (apply vid_eqb_eq in Y;contradiction);try reflexivity.
Qed.
Lemma typed st i e:(i<8)%nat -> (exists x,DutTrace.signal st 20 3 x) ->
 DutTrace.defined st e -> DutTrace.defined (select st i) e.
Proof.
 intros I [x [_ X]]. unfold DutTrace.defined.
 destruct (Z.eq_dec (RV.lhs e) 20) as [K|K].
 - rewrite K. destruct (RV.address e).
   + intros (a&H&F). rewrite X in H. injection H as <-. intros.
     exists (HMapBits (Build_SZ (Z.of_nat i) 3 false)). split;[reflexivity|].
     intros y B. destruct (F y B) as [z [_ H]]. cbn [hselect sz_select SZ_sz_ops szSelect] in H.
     injection H as _ <-. cbn [hselect sz_select SZ_sz_ops szSelect].
     eexists. split;[|reflexivity]. destruct (Z.testbit _ _);cbn;lia.
   + intros [v [_ V]]. rewrite X in V. injection V as _ <-.
     exists (Z.of_nat i). split;[change (0<=Z.of_nat i<8);lia|reflexivity].
 - unfold DutTrace.signal. rewrite (kept st i _ K). trivial.
Qed.
Theorem extend init env s j i :
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j -> (i<8)%nat ->
 ContGate.rst (fst(s j))=true -> EdgeRetire.rob_valid (fst(s j)) i=1 ->
 exists env' s',DutTrace.legal init env' s' (S j) /\ StqFastTypeQNoA.rv32im s' j /\
   Priority.event (env' j) (env'(S j)) (fst(s' j)) i /\ Slots.slot (env'(S j))=i /\
   forall k,(k<=j)%nat -> s' k=s k /\ env' k=env k.
Proof.
 intros L N I R V. destruct (ContGate.context _ _ _ _ L) as [d [_ [_ Reset]]].
 rewrite R in Reset.
 pose (next:=fun t=>if Nat.leb t j then env t else select (env j) i).
 assert (Eq:forall t,(t<=j)%nat -> next t=env t)
   by (intros t T;unfold next;now rewrite (proj2 (Nat.leb_le _ _) T)).
 assert (Z:next (S j)=select (env j) i) by (unfold next;now rewrite (proj2 (Nat.leb_gt (S j) j) ltac:(lia))).
 destruct (DutInput.at_edge _ _ _ _ L) as [d0 [_ [_ B]]].
 assert (Y:DutContinuation.typed_after next j).
 { intros ins X t T. unfold next. rewrite (proj2 (Nat.leb_gt _ _) T).
   destruct (DutEnvironment.necessary _ _ _ _ L) as (xs&rows&A&_&_&_&D).
   rewrite X in A. injection A as <-. apply Forall_forall. intros e H.
   exact (typed _ _ _ I (B _ _ _ Slots.selector_row) (proj1 (Forall_forall _ _) (D j ltac:(lia)) e H)). }
 destruct (DutExistence.extend _ _ _ _ _ L Eq Y) as (s'&K&A).
 exists next,s'. split;[apply A|]. split.
 - intros t b T. cbv zeta. unfold StqFastTypeAmoCause.opcode.
   rewrite !K by lia. exact (N t b T).
 - rewrite Z,Eq,K by lia. split.
   + split;[|exact (conj Reset V)]. unfold DutTrace.signal.
     rewrite kept by discriminate. exact Reset.
   + split;[change (Z.to_nat (Z.of_nat i)=i);apply Nat2Z.id|].
     intros k T. exact (conj (K k T) (Eq k T)).
Qed.
End PipelineExtend.
