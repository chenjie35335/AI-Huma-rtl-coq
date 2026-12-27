From Coq Require Import List ZArith Bool Lia PrimString Permutation.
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
From Huma Require Import HumaDutInitial.
Module InitialSweep.
Import DutInitial.
Definition rotate (xs:list RV.equation) :=
 match xs with []=>[] | h::tl=> tl++[h] end.
Definition update m rows outs :=
 NS.compute (declsVModuleDecl m) (rows++rotate outs).
Section Circuit.
Variable d:State.
Lemma total clk e s :
 exists t, trsVModuleItem d fmapEmpty HMapEmpty fmapEmpty (RV.drive clk e) s = Sret t.
Proof.
 unfold RV.drive. destruct (RV.clocked e);
 unfold RV.item,trsVModuleItem,trsVNonPortModuleItem;
 match goal with
 | |- context [match ?q with _ => _ end] =>
   destruct q
 end; eexists;reflexivity.
Qed.
Lemma run_total clk e body prev s :
 NS.items body=prev++[RV.drive clk e] ->
 exists t,trsVModuleItems d fmapEmpty HMapEmpty fmapEmpty body s=Sret t.
Proof.
 revert prev s. induction body as [i|i body IH]; intros [|a prev] s E;cbn [NS.items app] in E.
 - inversion E;subst. apply total.
 - destruct prev;discriminate.
 - injection E as _ E. destruct body;discriminate.
 - injection E as _ E. cbn [trsVModuleItems].
   destruct (trsVModuleItem d _ _ _ i s);apply (IH prev _ E).
Qed.
End Circuit.
Lemma round m ins outs rows s : ready m ins outs rows ->
 exists t,DutTrace.evaluate m s=Sret t /\ fst t=update m rows outs (fst s).
Proof.
 intros (M & I & O & R & _).
 assert (W:Forall NS.wf (rows++outs)).
 { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
 unfold generated_module,packed_circuit in M. rewrite I,O in M.
 clear I O. generalize dependent cells. intros ps M R.
 destruct outs as [|h tl];[discriminate|].
 unfold RV.circuit in M. revert M. destruct (fold_right _ _ ps) as [body|] eqn:B;intro M;[|discriminate].
 assert (Q:NS.items body=(flat_map (NS.pair clock_id) rows++map (RV.drive clock_id) tl)
     ++[RV.drive clock_id h]).
 { rewrite (NS.body_items _ _ _ _ _ R B),NS.output_items,map_app,app_assoc. reflexivity. }
 pose (d:=@declsVModuleDecl SZ_sz_ops RV.ids RV.ops m).
 destruct (run_total d _ _ _ _ (fst s,HMapEmpty) Q) as [t H].
 exists t. split.
 - subst d. inversion M;subst. exact H.
 - apply Forall_app in W as [A C].
   apply NS.success in H. rewrite (NS.body_items _ _ _ _ _ R B),NS.output_items in H.
   unfold NS.run in H. rewrite fold_left_app in H. fold (NS.run d) in H.
   apply (f_equal (@fst _ _)) in H.
   change (fst (NS.run d (map (RV.drive clock_id) (tl++[h])) (NS.run d (flat_map (NS.pair clock_id) rows) (fst s,HMapEmpty))) = fst t) in H.
   rewrite NS.run_outputs,NS.run_rows in H by
    (try exact A;apply Forall_app;inversion C;subst;auto).
   unfold update,NS.compute. rewrite fold_left_app. exact (eq_sym H).
Qed.
Definition boot ins rows : IFF :=
 (hupds (hfilter (map RV.lhs ins) (seed ins))
   (hfilter (map RV.lhs (DutTrace.regs rows)) (seed (DutTrace.regs rows))),HMapEmpty).
Definition stage m ins outs rows n :=
 Nat.iter n (update m rows outs) (fst (boot ins rows)).
Definition settled m ins outs rows :=
 exists n, stage m ins outs rows (S n)=stage m ins outs rows n /\
 Forall (DutTrace.defined (stage m ins outs rows n)) (rows++outs).
Section Execution.
Variables (m:@VModuleDecl Z) (ins outs rows:list RV.equation).
Hypothesis R:ready m ins outs rows.
Lemma reachable n :
 exists t,chain (boot ins rows) (DutTrace.evaluate m) t /\ fst t=stage m ins outs rows n.
Proof.
 induction n as [|n [s [C U]]].
 - exists (boot ins rows). split;[constructor|reflexivity].
 - destruct (round _ _ _ _ s R) as (t & E & V). exists t. split.
   + exact (chain_step C E).
   + rewrite V,U. reflexivity.
Qed.
Lemma number t : chain (boot ins rows) (DutTrace.evaluate m) t ->
 exists n, fst t=stage m ins outs rows n.
Proof.
 intro C. induction C as [|s t C [n U] H].
 - exists O. reflexivity.
 - destruct (round _ _ _ _ s R) as (v & E & V). rewrite H in E. injection E as <-.
   exists (S n). rewrite V,U. reflexivity.
Qed.
Lemma closure : settled m ins outs rows <->
 exists t,DutTrace.cycle m ins outs rows (seed ins)
   (hfilter (map RV.lhs (DutTrace.regs rows)) (seed (DutTrace.regs rows))) t.
Proof.
 split.
 - intros (n & Fix & Valid). destruct (reachable n) as (s & C & U).
   destruct (round _ _ _ _ s R) as (t & E & V).
   rewrite U in V. change (fst t=stage m ins outs rows (S n)) in V.
   rewrite Fix in V. exists t. split.
   + split;[exact (chain_step C E)|].
     change (DutTrace.evaluate m (fst t,HMapEmpty)=Sret t).
     rewrite V,<-U. exact E.
   + rewrite V. now apply Forall_app.
 - intros (t & [C Fix] & Valid).
   destruct (number _ C) as [n U].
   destruct (round _ _ _ _ t R) as (v & E & V). rewrite Fix in E. injection E as <-.
   exists n. split.
   + rewrite U in V. exact (eq_sym V).
   + rewrite <-U. now apply Forall_app.
Qed.
Theorem legal_zero : settled m ins outs rows ->
 exists snapshots,DutTrace.legal (seed (DutTrace.regs rows)) (fun _=>seed ins) snapshots O.
Proof.
 intro S. destruct (proj1 closure S) as [t T].
 destruct R as (M & I & O1 & D & St & Inp & Rst).
 exists (fun _=>t),m,ins,outs,rows. refine (conj M (conj I (conj O1 (conj D _)))).
 refine (conj St (conj Rst _)). intros j J. assert (j=O) as -> by lia.
 exact (conj Inp (conj T (Forall_nil _))).
Qed.
End Execution.
Theorem concrete_chain :
 exists m ins outs rows,ready m ins outs rows /\
 (forall n,exists t,chain (boot ins rows) (DutTrace.evaluate m) t /\ fst t=stage m ins outs rows n) /\
 (settled m ins outs rows -> exists snapshots,
   DutTrace.legal (seed (DutTrace.regs rows)) (fun _=>seed ins) snapshots O).
Proof.
 destruct initialized as (m & ins & outs & rows & R). exists m,ins,outs,rows.
 exact (conj R (conj (reachable _ _ _ _ R) (legal_zero _ _ _ _ R))).
Qed.
End InitialSweep.
