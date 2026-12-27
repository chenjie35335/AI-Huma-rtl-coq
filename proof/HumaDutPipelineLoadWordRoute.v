From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadTree HumaDutExLoadAudit HumaDutExLoadLast HumaDutExLoadMux
 HumaDutExLoadQueue.
From Huma Require Import HumaDutExLoadOrigin.
From Huma Require Import HumaDutExLoadWitness.
From Huma Require Import HumaDutPipelineLoadWordPort HumaDutPipelineLoadWordBank HumaDutExLoadResolve
 HumaDutExLoadPort HumaDutPc HumaDutLoadCore.
Module PipelineLoadWordRoute.
Import ExLoadPort ExLoadAudit ExLoadResolve.
Definition row st p:=match act p with
 | Write b=>exists r z,In r PipelineLoadWordPort.ports /\ In z ExLoadOrigin.branches /\
  outer r=ExLoadTree.raw b /\ addr r=addr (ExLoadQueue.bank (snd (snd (fst z)))) /\
  index st (ExLoadTree.meta b)=ExLoadWitness.slot st z
 | _=>True end.
Local Definition linked st p (pair:ExLoadPort.port * ExLoadOrigin.branch) :=
 let r:=fst pair in let z:=snd pair in match act p with
 | Write b=> outer r=ExLoadTree.raw b /\ addr r=addr (ExLoadQueue.bank (snd (snd (fst z)))) /\
  index st (ExLoadTree.meta b)=ExLoadWitness.slot st z
 | _=>True end.
Local Lemma projected st xs pairs:
 Forall2 (linked st) xs pairs ->
 (forall r z, In (r,z) pairs -> In r PipelineLoadWordPort.ports /\ In z ExLoadOrigin.branches) ->
 Forall (row st) xs.
Proof.
 intro H. induction H as [|p [r z] xs ys P C IH];intro S;constructor.
 - destruct (S r z (or_introl eq_refl)) as [R Z].
   unfold row,linked in *. destruct (act p);try exact I.
   exists r,z. exact (conj R (conj Z P)).
 - apply IH. intros u v M. apply S. now right.
Qed.
Lemma table st:Forall (row st) operations.
Proof.
 do 8 (apply Forall_cons;[exact I|]).
 apply (projected st _ (combine PipelineLoadWordPort.ports ExLoadOrigin.branches)).
 - do 4 (apply Forall2_cons; [exact (conj eq_refl (conj eq_refl eq_refl))|]). constructor.
 - intros r z H. split;[eapply in_combine_l|eapply in_combine_r];eassumption.
Qed.
Local Lemma next_pair {A B} (P:A->B->Prop) a b l r:
 Forall2 P (a::l) (b::r) -> P a b /\ Forall2 P l r.
Proof. intro C. inversion C. now split. Qed.
Lemma valid:Forall (fun z=>ExLoadQueue.valid (snd (snd (fst z))) (fst (fst (snd (fst z))))) ExLoadOrigin.branches.
Proof.
 pose proof ExLoadQueue.checks as C.
 do 4 (apply next_pair in C as [H C]; apply Forall_cons;[exact H|]; clear H).
 constructor.
Qed.
Theorem issued init env s k q b:DutTrace.legal init env s k ->
 let st:=fst(s k) in ExLoadLast.issued st q b ->
 let a:=index st (ExLoadTree.meta b) in 0<=a<64 /\
 word st (id (ExLoadTree.raw b))=PipelineLoadWordBank.read st a.
Proof.
 intros L st [_ [p [V W]]] a.
 destruct (ExLoadOrigin.included _ _ _ _ _ V) as [x [N _]].
 pose proof (proj1 (Forall_forall _ _) (table st) p (in_combine_r _ _ _ _ N)) as M.
 unfold row in M. rewrite W in M. destruct M as (r&z&R&Z&O&A&T).
 destruct (proj1 (Forall_forall _ _) valid z Z) as (_&G&I&J&_&_&D&_).
 destruct (ExLoadMux.frame _ _ _ _ L) as (d&H&U).
 pose proof (tap_bit _ _ H _ _ _ G) as X.
 pose proof (LoadLogic.mux _ _ H _ _ _ 6 _ _ _ _ _ _ D ltac:(lia) X
    (PhysicalPc.get _ _ H _ _ _ _ I) (PhysicalPc.get _ _ H _ _ _ _ J)) as Y.
 pose proof (proj1 (Forall_forall _ _) PipelineLoadWordPort.verified r R) as B.
 unfold a. rewrite T,<-O. split;[exact (proj1 Y)|].
 apply (PipelineLoadWordPort.access d st H _ _ B U (proj1 Y)). rewrite A. exact (proj2 Y).
Qed.
End PipelineLoadWordRoute.
