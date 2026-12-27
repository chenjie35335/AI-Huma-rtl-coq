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
Local Opaque inputs cells outputs declsVModuleDecl.
From Huma Require Import HumaDutInputPass HumaDutInputState HumaDutInput HumaDutFrame.
From Huma Require Import HumaDutEdgeState HumaDutEdgePass.
From Huma Require Import HumaDutDivTotal HumaDutInitial HumaDutEdge.
Module Advance.
Import EdgeState InputState.

Lemma access xs ys k a : haccessV xs k=Some a ->
 haccessV (hbinUStr1 hupds xs ys) k =
 Some (match haccessV ys k with Some b => hupds a b | None => a end).
Proof.
 induction xs as [|[j v] xs IH]; [discriminate|].
 cbn [hbinUStr1 haccessV].
 destruct (@vid_eqb RV.ids RV.ops k j) eqn:Y; [|exact IH].
 apply vid_eqb_eq in Y. subst j. intros [= ->].
 pose proof (haccessV_find ys k HMapEmpty) as F.
 pose proof (haccessV_find ys k (HMapBits (Build_SZ 0 0 false))) as G.
 destruct (find _ ys), (haccessV ys k); try congruence.
Qed.
Lemma merged s u k a : HMapStrEmpty s -> HMapStrEmpty u ->
 hfind [HEltVid k] s=Some a ->
 hfind [HEltVid k] (hupds s u)=Some
 (match hfind [HEltVid k] u with Some b => hupds a b | None => a end).
Proof.
 destruct s as [| | |xs],u as [| | |ys]; intros F G E; try contradiction; try discriminate; try exact E.
 cbn [hupds hfind hmove haccessO] in *.
 destruct (haccessV xs k) eqn:H; [|discriminate]. inversion E; subst.
 unfold hbinUStr. rewrite haccessV_app,(access _ _ _ _ H). now destruct (haccessV ys k).
Qed.
Definition patch e (u:option State) :=
 match u with
 | None => True
 | Some b => exists y, 0<=y<2^RV.width e /\
   let z:=HMapBits (Build_SZ y (RV.width e) false) in
   match RV.address e with None => b=z | Some _ => exists i,b=HMapArr [(i,z)] end
 end.
Lemma keep s u ks e :
 HMapStrEmpty s -> HMapStrEmpty u -> In (RV.lhs e) ks ->
 DutTrace.defined s e -> patch e (hfind [HEltVid (RV.lhs e)] u) ->
 DutTrace.defined (hfilter ks (hupds s u)) e.
Proof.
 intros F G K. unfold DutTrace.defined,DutTrace.signal,patch,sfind.
 destruct (RV.address e).
 - intros [a [A D]] P. destruct (hfind _ s) eqn:B; [|discriminate]. injection A as ->.
   pose proof (filtered_some _ _ _ _ K (merged _ _ _ _ F G B)) as H.
   rewrite H. eexists. split;[reflexivity|].
   destruct (hfind _ u);[|exact D]. destruct P as [y [Y [k ->]]].
   destruct a as [|b|xs|zs]; try exact D;
    try (destruct (D 0 ltac:(lia)) as [? [_ Q]];discriminate).
   intros i I. cbn [hupds hselect array_select hmap_array_ops].
   destruct (Z.eq_dec k (sz_norm (Build_SZ i 12 false))) as [->|N].
   + exists y. split;[exact Y|apply hselectA_single_upd_bits].
   + rewrite hselectA_single_upd_neq by exact N. exact (D i I).
 - intros [v [V A]] P. destruct (hfind _ s) eqn:B; [|discriminate]. injection A as ->.
   pose proof (filtered_some _ _ _ _ K (merged _ _ _ _ F G B)) as H.
   rewrite H. destruct (hfind _ u);[|now exists v].
   destruct P as [y [Y ->]]. now exists y.
Qed.

Lemma bits d st e v : DutInitial.sized e -> DutEdge.resized e ->
 NS.rhs d st e=Sret v -> exists y,0<=y<2^RV.width e /\ v=HMapBits (Build_SZ y (RV.width e) false).
Proof.
 intros W [x R]. unfold NS.rhs. rewrite R. unfold RV.resize,RV.cast. cbn [evalExpr sfbits].
 destruct (evalExpr d fmapEmpty [] st HMapEmpty x) as [a|]; [|discriminate].
 destruct (DivTotal.resize (RV.width e) (hbits a) W) as [y [Y E]].
 intro T. inversion T; subst v. exists y. split;[exact Y|]. exact (f_equal HMapBits E).
Qed.
Lemma tick d clk e s :
 HMapStrEmpty (snd s) -> hfind [HEltVid (RV.lhs e)] (snd s)=None ->
 RV.clocked e=true -> DutInitial.sized e -> DutEdge.resized e ->
 patch e (hfind [HEltVid (RV.lhs e)] (snd (EdgePass.tick d clk e s))).
Proof.
 intros F N C W R.
 assert (Q:forall v, NS.rhs d (fst s) e=Sret v -> exists y,0<=y<2^RV.width e /\ v=HMapBits (Build_SZ y (RV.width e) false)) by (intro v;exact (bits d (fst s) e v W R)).
 destruct e as [x w [|] a e]; [|discriminate]. destruct s as [st u].
 unfold EdgePass.tick, NS.tick,RV.drive,RV.item,trsVModuleItem,
   trsVNonPortModuleItem,trsVModuleOrGenerateItem,trsVModuleCommonItem.
 cbn [RV.clocked RV.rhs RV.lhs RV.address trsVStatementItem lvposfind].
 unfold declfind,ctxEval,ctxfind. cbn [hpos].
 unfold NS.rhs in Q. cbn [fst snd RV.rhs RV.lhs RV.width] in Q,N,F |- *.
 destruct a as [a|]; cbn [lvposfind]; unfold declfind; cbn [hpos]; destruct (haccessO d x); try match goal with |- patch ?r _ => exact (eq_ind_r (patch r) (I:patch r None) N) end.
 - destruct (evalExpr d fmapEmpty [] st HMapEmpty a); [|match goal with |- patch ?r _ => exact (eq_ind_r (patch r) (I:patch r None) N) end].
   destruct (sfbits _) as [ind|]; [|match goal with |- patch ?r _ => exact (eq_ind_r (patch r) (I:patch r None) N) end].
   destruct (evalExpr d fmapEmpty [] st HMapEmpty e) eqn:B; [|match goal with |- patch ?r _ => exact (eq_ind_r (patch r) (I:patch r None) N) end].
   destruct (Q _ eq_refl) as [y [Y ->]]. match goal with |- patch ?r _ => change (patch r (hfind [HEltVid x] (hmergeR u (HMapStr [(x,HMapArr [(sz_norm ind,HMapBits (Build_SZ y w false))])] )))) end.
   rewrite hmergeR_hfind by (try exact F;exact I).
   cbn [hfind hmove haccessO haccessV]. rewrite vid_eqb_refl.
   exists y. split;[exact Y|]. eexists; reflexivity.
 - destruct (evalExpr d fmapEmpty [] st HMapEmpty e) eqn:B; [|match goal with |- patch ?r _ => exact (eq_ind_r (patch r) (I:patch r None) N) end].
   destruct (Q _ eq_refl) as [y [Y ->]]. match goal with |- patch ?r _ => change (patch r (hfind [HEltVid x] (hmergeR u (HMapStr [(x,HMapBits (Build_SZ y w false))])))) end.
   rewrite hmergeR_hfind by (try exact F;exact I).
   cbn [hfind hmove haccessO haccessV]. rewrite vid_eqb_refl.
   exists y. now split.
Qed.

Lemma walk d clk xs e s :
 NoDup (map RV.lhs xs) -> In e xs -> HMapStrEmpty (snd s) ->
 hfind [HEltVid (RV.lhs e)] (snd s)=None ->
 RV.clocked e=true -> DutInitial.sized e -> DutEdge.resized e ->
 patch e (hfind [HEltVid (RV.lhs e)] (snd (EdgePass.walk d clk xs s))).
Proof.
 revert s. induction xs as [|x xs IH]; intros s D L F N C W R; [contradiction|].
 inversion D as [|? ? Fresh Rest]; subst.
 change (patch e (hfind [HEltVid (RV.lhs e)] (snd (EdgePass.walk d clk xs (EdgePass.tick d clk x s))))).
 pose proof (InputPass.drive_shape d clk x s F) as G.
 destruct L as [->|L].
 - rewrite EdgePass.walk_frame by assumption. now apply tick.
 - apply IH;try assumption.
   change (hfind [HEltVid (RV.lhs e)] (snd (EdgePass.walk d clk [x] s))=None).
   rewrite EdgePass.walk_frame by (try assumption;intros [E|[]];apply Fresh; rewrite E;now apply in_map).
   exact N.
Qed.
Lemma updated d clk ins outs ps rows m s e :
  RV.circuit clk ins outs ps = Some m ->
  unpack_pages ps = Some rows ->
  NoDup (map RV.lhs (rows ++ outs)) ->
  trsVModuleDecl_IFF d fmapEmpty HMapEmpty fmapEmpty m s = Sret s ->
  In e rows -> RV.clocked e=true -> DutInitial.sized e -> DutEdge.resized e ->
  patch e (hfind [HEltVid (RV.lhs e)] (snd s)).
Proof.
  destruct outs as [|h tl]; [discriminate|].
  unfold RV.circuit. destruct (fold_right _ _ ps) as [body|] eqn:B; [|discriminate].
  intros M R N Fix I C A E. inversion M; subst m.
  apply NS.success in Fix.
  rewrite (NS.body_items _ _ _ _ _ R B), NS.output_items in Fix.
  unfold NS.run in Fix. rewrite fold_left_app in Fix.
  let start := constr:((fst s,HMapEmpty) : IFF) in
  change (NS.run d (map (RV.drive clk) (tl++[h]))
       (NS.run d (flat_map (NS.pair clk) rows) start) = s) in Fix.
  pose proof (Permutation_app_head rows (Permutation_cons_append tl h)) as P.
  pose proof (Permutation_NoDup (Permutation_map RV.lhs P) N) as ND.

  rewrite EdgePass.outs_walk, EdgePass.rows_walk in Fix. unfold EdgePass.walk in Fix.
  rewrite <- fold_left_app in Fix. rewrite <- Fix at 1.
  exact (walk d clk _ e (fst s,HMapEmpty) ND (in_or_app _ _ _ (or_introl I)) Logic.I eq_refl C A E).
Qed.
Lemma advance m ins outs rows start env snapshots j :
 generated_module=Some m -> unpack_pages inputs=Some ins -> unpack_pages outputs=Some outs ->
 unpack_pages cells=Some rows -> DutTrace.prefix m ins outs rows start env snapshots j ->
 Forall (DutTrace.defined (DutTrace.state_at rows start snapshots j)) (DutTrace.regs rows) ->
 Forall (DutTrace.defined (DutTrace.state_at rows start snapshots (S j))) (DutTrace.regs rows).
Proof.
 intros M I O R [Init [_ Samples]] Prev.
 assert (W : Forall NS.wf (rows ++ outs)).
 { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
 pose proof (dut_unique _ _ R O) as N.
 unfold generated_module, packed_circuit in M. rewrite I,O in M.
 assert (F : forall i, (i <= j)%nat -> HMapStrEmpty (snd (snapshots i))).
 { intros i L. pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ (Samples i L)) as Fix.
   exact (proj1 (InputPass.one_round (@declsVModuleDecl SZ_sz_ops RV.ids RV.ops m) _ _ _ _ _ _
     (snapshots i) (snapshots i) M R W Fix)). }
 pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ (Samples j ltac:(lia))) as Fix.
 destruct (state_filtered rows start snapshots j (DutInput.start_shape _ _ R Init)
   ltac:(intros; apply F;lia)) as [a [B E]].
 apply Forall_forall. intros e L. cbn [DutTrace.state_at].
 apply keep.
 - rewrite E. now apply filtered_shape.
 - apply F;lia.
 - now apply in_map.
 - exact (proj1 (Forall_forall _ _) Prev e L).
 - apply filter_In in L as [L C].
   exact (updated _ _ _ _ _ _ _ _ _ M R N Fix L C
     (proj1 (Forall_forall _ _) (DutInitial.widths _ _ R) e L)
     (proj1 (Forall_forall _ _) (DutEdge.pages_resized _ _ R) e L)).
Qed.

End Advance.
