From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained
 HumaDutSqNextEntries HumaDutCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutGprOriginCert HumaDutStqWrite.
From Huma Require Import HumaDutGprPermitPins HumaDutWbRobPending HumaDutWbRob HumaDutWbRobCapture HumaDutMatchExtract.
Import WbRobMask WbRobRest.

From Huma Require Import HumaDutResultCheck HumaDutPtwNextDrobCheck HumaDutNpcDeepLdEval HumaDutWbRobLanes.
Module PipelineLoadPfCheck.
Import WbRob GprPermitFast NpcDeepLdEval.
Definition drives_b (f:lookup_fn) l w e :=
  match f (ReadZero.page l) (idx l) with
  | Some (RV.Eqn j u false None x) => (j =? id l) && (u =? w) && ResultCheck.same x (RV.resize w e)
  | _ => false end.
Lemma drives_ok f l w e : drives_b f l w e=true -> eqn_at f l w e.
Proof.
  unfold drives_b,eqn_at. destruct (f _ _) as [[j u [] [a|] y]|];try discriminate.
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (ResultCheck.sound _ _ X).
Qed.
Definition marker src (slot:bool):=match src with
 |Start q=>op (if slot then b (flags q) else c (flags q))
 |Next l=>tap_expr 1 (ReadZero.t l 7 (if slot then 2 else 1)) end.
Definition added (k:nat) := match k with
 |6%nat=>node 282593|7%nat=>node 282566|8%nat=>node 282539|9%nat=>node 282515|_=>RV.lit 1 0 end.
Definition other (k:nat) := match k with
 |6%nat=>node 282592|7%nat=>node 282565|8%nat=>node 282538|9%nat=>node 282514
 |10%nat=>tap_expr 1 (ReadZero.t (L 95800 0 0) 166 162)
 |11%nat=>tap_expr 1 (ReadZero.t (L 95806 0 0) 166 162)
 |12%nat=>tap_expr 1 (ReadZero.t (L 95812 0 0) 166 162)
 |_=>RV.lit 1 0 end.
Definition clear (k:nat):=match k with
 |10%nat=>node 57574|11%nat=>node 57586|12%nat=>node 57597|_=>RV.lit 1 0 end.
Definition rec:= (Z*Z*Z*Z)%type.
Definition check f inp k src g s (xs:rec):=
 let ' (((m,p),r),y):=xs in let u:=updated s in
 drives_b f (cell m) 1 (VExprBinOp VBinBOr (marker src true) (added k)) &&
 drives_b f (c u) 1 (VExprBinOp VBinBOr (marker src false) (other k)) &&
 drives_b f (cell p) 1 (la (clear k) (op (c u))) &&
 drives_b f (cell r) 1 (VExprCond (op (cell p)) (RV.lit 1 0) (op (cell m))) &&
 drives_b f (b u) 1 (VExprCond (node g) (op (cell r)) (op (cell y))) &&
 match inp (ReadZero.page (cell y)) (idx (cell y)) with
 |Some (RV.Eqn h _ _ None _)=>h=?id (cell y)|_=>false end.
Definition tag (e:event):=match id(filter_bits e) with
 |89699=>6%nat|89713=>7%nat|89727=>8%nat|89742=>9%nat|89756=>10%nat|89770=>11%nat|89784=>12%nat|_=>O end.
Fixpoint tail f inp src us xs:=match us,xs with
 |[],[]=>true
 |e::es,y::ys=>check f inp (tag e) src (id(change_en e)) (port e) y && tail f inp (Next(out(port e))) es ys
 |_,_=>false end.
Fixpoint front f inp n src ws ss us xs:=match ws,ss,xs with
 |[],[],_=>tail f inp src us xs
 |w::vs,s::rs,y::ys=>check f inp O src (sel w n) s y && front f inp n (Next(out s)) vs rs us ys
 |_,_,_=>false end.
Definition test f inp n xs:=let r:=WbRobPending.entry n in let t:=WbRobEdge.entry n in
 (id (b (flags (init r)))=?SqNextEntries.start (n mod 8) (n/8)+21) &&
 (id (c (flags (init r)))=?SqNextEntries.start (n mod 8) (n/8)+22) &&
 front f inp n (Start(init r)) (rev winners) (stages r) (suffix t) xs.
Lemma restore ps ins k src g s xs:
 check (PtwDrobCheck.cache cells ps) (PtwDrobCheck.cache inputs ins) k src g s xs=
 check (row_at cells) (row_at inputs) k src g s xs.
Proof. destruct xs as [[[m p] r] y]. unfold check,drives_b. now rewrite !PtwDrobCheck.cache_ok. Qed.
Lemma restored ps ins n xs:
 test (PtwDrobCheck.cache cells ps) (PtwDrobCheck.cache inputs ins) n xs=
 test (row_at cells) (row_at inputs) n xs.
Proof.
 unfold test. f_equal.
 generalize (Start(init (WbRobPending.entry n))) (rev winners) (stages (WbRobPending.entry n)) (suffix (WbRobEdge.entry n)).
 intros src ws. revert xs src. induction ws as [|w ws IH].
 - intros xs src [|s ss] us;[|reflexivity]. cbn [front]. revert xs src.
   induction us as [|e es I];intros [|y ys] src;try reflexivity. cbn [tail]. now rewrite restore,I.
 - intros [|y ys] src [|s ss] us;try reflexivity. cbn [front]. now rewrite restore,IH.
Qed.
End PipelineLoadPfCheck.
