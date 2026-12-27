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
From Huma Require Import HumaDutInitial HumaDutInitialSweep HumaDutInitialBoot HumaDutInitialOrder
 HumaDutDivChecks HumaDutDivTotal HumaDutInputState HumaDutEdge HumaDutFrame.
Module InitialPass.
Import Unique InitialBoot InitialOrder.
Lemma check_app xs ys t :
 check (xs++ys) t=match check xs t with Some u=>check ys u|_=>None end.
Proof.
 revert t. induction xs as [|x xs IH];intro t;[reflexivity|].
 cbn [app check]. destruct (RV.clocked x);[apply IH|].
 destruct (RV.lhs x);try reflexivity. destruct (_ && _);auto.
Qed.
Lemma streamed ps xs f :
 (forall t,f [] t=Some t) ->
 (forall ys zs t, f (ys++zs) t=match f ys t with Some u=>f zs u|_=>None end) ->
 unpack_pages ps=Some xs -> forall t,InitialOrder.stream f ps t=f xs t.
Proof.
 Local Transparent unpack_pages.
 intros N A. unfold unpack_pages. revert xs.
 induction ps as [|p ps IH];intros xs E t;[inversion E;subst;now rewrite N|].
 cbn [fold_right] in E. cbn [InitialOrder.stream].
 destruct (RV.decode p) as [ys|];[|discriminate].
 destruct (fold_right _ _ ps);[|discriminate]. inversion E;subst. rewrite A.
 destruct (f ys t);[now apply IH|reflexivity].
Qed.
Local Opaque unpack_pages.
Lemma audit ins outs rows :
 unpack_pages inputs=Some ins -> unpack_pages outputs=Some outs -> unpack_pages cells=Some rows ->
 Forall (fun e=>RV.clocked e=false) outs /\ exists t u,
 insert (ins++DutTrace.regs rows) Leaf=Some t /\ check (rows++InitialSweep.rotate outs) t=Some u.
Proof.
 intros I O R. pose proof InitialOrder.ordered as D. unfold InitialOrder.audit in D.
 rewrite (Unique.stream_ok _ _ I),O in D. rewrite Unique.append.
 destruct (insert ins Leaf) as [v|];[|discriminate].
 rewrite (streamed _ _ registers (fun _=>eq_refl) ltac:(intros;unfold registers;rewrite filter_app;apply Unique.append) R) in D.
 unfold registers in D. unfold DutTrace.regs.
 destruct (insert (filter RV.clocked rows) v) as [t|];[|discriminate].
 rewrite (streamed _ _ check (fun _=>eq_refl) check_app R) in D.
 destruct (check rows t) as [w|] eqn:B;[|discriminate].
 destruct outs as [|h tl];[discriminate|]. apply andb_true_iff in D as [F D].
 split.
 - apply Forall_forall. intros e J. apply negb_true_iff. exact (proj1 (forallb_forall _ _) F e J).
 - destruct (check (tl++[h]) w) as [u|] eqn:E;[|discriminate].
   exists t,u. split;[reflexivity|]. rewrite check_app,B. exact E.
Qed.
Definition lookup k s:=hfind [HEltVid (Zpos k)] s.
Definition set (s:State) k v:=hmergeR s (HMapStr [(Zpos k,v)]).
Lemma set_lookup s k j v : HMapStrEmpty s ->
 lookup j (set s k v)=if Pos.eqb j k then Some v else lookup j s.
Proof.
 intro F. unfold lookup,set. rewrite hmergeR_hfind by (try exact F; exact I).
 cbn [hfind hmove haccessO haccessV].
 destruct (Pos.eqb_spec j k) as [->|N];[now rewrite vid_eqb_refl|].
 destruct (vid_eqb _ _) eqn:E;[apply vid_eqb_eq in E;congruence|reflexivity].
Qed.
Lemma read d s j v : Frame.rd d s (Zpos j)=Sret v ->
 NS.declared d (Zpos j) /\ lookup j s=Some v.
Proof.
 unfold Frame.rd,wfind,declfind. cbn [hpos]. destruct (haccessO _ _) eqn:E;[|discriminate].
 intro Y. split;[eexists;exact E|].
 unfold hfind2 in Y. change (match lookup j s with Some x=>Sret x |None=>Fail TrsUndriven end=Sret v) in Y.
 destruct (lookup j s);congruence.
Qed.
Lemma hold d s xs t u j :
 check xs t=Some u -> HMapStrEmpty s -> mem j t=true ->
 lookup j (NS.compute d xs s)=lookup j s.
Proof.
 revert s t. induction xs as [|e xs IH];intros s t E F P;[reflexivity|].
 change (lookup j (NS.compute d xs (NS.write d s e))=lookup j s).
 cbn [check] in E. unfold NS.write,NS.val. destruct (RV.clocked e);[exact (IH s t E F P)|].
 destruct (RV.lhs e) as [|k|];try discriminate.
 destruct (_ && _) eqn:B;[|discriminate]. apply andb_true_iff in B as [M _].
 apply negb_true_iff in M.
 destruct (haccessO _ _);[destruct (NS.rhs _ _ _)|];try exact (IH s _ E F (keep k _ _ P)).
 assert (A:HMapStrEmpty (set s k v)) by (apply hmergeR_HMapStrEmpty;[exact F|exact I]).
 transitivity (lookup j (set s k v));[exact (IH _ _ E A (keep k _ _ P))|].
 rewrite (set_lookup _ k j _ F). destruct (Pos.eqb_spec j k);congruence.
Qed.
Lemma provide d s t k v : available d s t -> HMapStrEmpty s ->
 NS.declared d (Zpos k) -> available d (set s k v) (add k t).
Proof.
 intros A F D j J. destruct (prior _ _ _ J) as [<-|P].
 - exists v. rewrite Frame.read_eq by exact D. unfold sfind.
   fold (lookup k (set s k v)). rewrite (set_lookup s k k v F),Pos.eqb_refl. reflexivity.
 - destruct (Pos.eqb_spec j k) as [->|N].
   + exists v. rewrite Frame.read_eq by exact D. unfold sfind.
     fold (lookup k (set s k v)). rewrite (set_lookup s k k v F),Pos.eqb_refl. reflexivity.
   + destruct (A _ P) as [u U]. destruct (read _ _ _ _ U) as [Dec L].
     exists u. rewrite Frame.read_eq by exact Dec. unfold sfind.
     fold (lookup j (set s k v)). rewrite (set_lookup s k j v F),(proj2 (Pos.eqb_neq _ _) N),L. reflexivity.
Qed.
Definition typed d e := NS.declared d (RV.lhs e) /\ NS.wf e /\
 DutInitial.sized e /\ DutEdge.resized e.
Lemma pass d xs s t u :
 check xs t=Some u -> NoDup (map RV.lhs xs) -> Forall (typed d) xs ->
 HMapStrEmpty s -> available d s t ->
 let final:=NS.compute d xs s in
 NS.compute d xs final=final /\ Forall (fun e=>RV.clocked e=false -> DutTrace.defined final e) xs.
Proof.
 revert s t. induction xs as [|e xs IH];intros s t E N T F A final;[split;[reflexivity|constructor]|].
 inversion N as [|? ? Fresh Rest];subst. inversion T as [|? ? [D [W [Size Resize]]] More];subst.
 assert (FE:final=NS.compute d xs (NS.write d s e)) by reflexivity.
 change (NS.compute d xs (NS.write d final e)=final /\ Forall (fun x=>RV.clocked x=false -> DutTrace.defined final x) (e::xs)).
 pose proof E as All. cbn [check] in E. destruct (RV.clocked e) eqn:C.
 - unfold NS.write,NS.val in FE |- *. rewrite C in FE |- *. rewrite FE.
   destruct (IH _ _ E Rest More F A) as [P Q]. split;[exact P|constructor;[congruence|exact Q]].
 - destruct (RV.lhs e) as [|k|] eqn:K;try discriminate.
   destruct (_ && _) eqn:B;[|discriminate]. apply andb_true_iff in B as [_ X].
   assert (Reads:forall j,mem j t=true -> exists v,
    Frame.rd d s (Zpos j)=Sret v /\ Frame.rd d final (Zpos j)=Sret v).
   { intros j P. destruct (A _ P) as [v V]. exists v. split;[exact V|].
     destruct (read _ _ _ _ V) as [Dec L]. rewrite Frame.read_eq by exact Dec.
     unfold sfind. fold (lookup j final).
     unfold final. rewrite (hold _ _ _ _ _ _ All F P),L. reflexivity. }
   destruct (DivTotal.total _ _ _ _ _ Size Resize X Reads) as (y & Range & V & V').
   pose (v:=Frame.bits (RV.width e) y).
   assert (Decl:NS.declared d (Zpos k)) by exact D.
   destruct D as [ty H]. unfold NS.write,NS.val in FE |- *.
   rewrite C,K,H,V in FE. rewrite C,K,H,V'.
   assert (Fs:HMapStrEmpty (set s k v)) by (apply hmergeR_HMapStrEmpty;[exact F|exact I]).
   destruct (IH _ _ E Rest More Fs (provide _ _ _ k v A F Decl)) as [P Q].
   assert (Seen:lookup k final=Some v).
   { change (final=NS.compute d xs (set s k v)) in FE. rewrite FE.
     rewrite (hold _ _ _ _ _ _ E Fs (present k t)),(set_lookup _ _ _ _ F),Pos.eqb_refl. reflexivity. }
   assert (Eq:hmergeR final (HMapStr [(Zpos k,v)])=final).
   { apply NS.absorbed;[|exact Seen]. rewrite FE. apply NS.preserved;[exact Fresh|].
     apply NS.after_write. left. auto. }
   split.
   + change (NS.compute d xs (hmergeR final (HMapStr [(Zpos k,v)]))=final). rewrite Eq,FE. exact P.
   + constructor.
     * intros _. unfold DutTrace.defined. rewrite (W C),K. exists y. split;[exact Range|].
       unfold sfind. fold (lookup k final). rewrite Seen. reflexivity.
     * rewrite FE. exact Q.
Qed.
End InitialPass.
