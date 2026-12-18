# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Vertex-weighted graph burning with maximum delay three

## Original statement

    Let \(G\) be a nonempty finite simple connected graph with a positive integer transmission delay \(w(v)\) at each vertex. Write \(n=|V(G)|\) and \(w_{\max}=\max_{v\in V(G)}w(v)\). Let \(b_w(G)\) be the earliest round by which a legal source calendar can activate every vertex.
    
    Does every such graph with \(w_{\max}=3\) satisfy
    \[
    b_w(G)\le \left\lceil\sqrt{n w_{\max}}\right\rceil
    \]
    for every graph order \(n\ge 1\)?

## Source or original work

    Tianxing Yu, Disproving the Vertex-Weighted Graph Burning Conjecture and Tighter General Upper Bounds, arXiv 2612.24508v1, Section 5, Question 5.2, page 10, fixed maximum delay 3.

## Definitions and assumptions

    Rounds are numbered \(1,2,\ldots\), and all vertices start inactive. In round \(t\), the calendar can choose no source or choose one vertex that is inactive at the start of the round. Source selection and transmission occur concurrently. A selected source activates in that round, and a vertex receiving fire activates in the round it receives it. A vertex \(v\) first activated in round \(t\) transmits to all its neighbors in round \(t+w(v)\). Activated vertices stay active. A calendar completes by round \(k\) if every vertex is active at the end of that round.

## Source attribution

Authors: Tianxing Yu

Location: Section 5, Question 5.2, page 10, fixed maximum delay 3

Abdoli Masinan, Ataiy, Mehrabiun and Rahmani introduced the burning model and proposed the exact bound in Conjecture 3.3. Tianxing Yu asked whether it holds at maximum delay 3 for all graph orders in Question 5.2 and left this case open in v1.

Previous manuscript commit: `4effa2c018f52e2c745b051f2e167712f6c3ab27`

## 中文题名

最大延迟为三的顶点加权图燃烧上界

## 中文题面

设 \(G\) 是非空有限简单连通图，每个顶点 \(v\) 都有正整数传播延迟 \(w(v)\)。记 \(n=|V(G)|\) 和 \(w_{\max}=\max_{v\in V(G)}w(v)\)。记 \(b_w(G)\) 为合法点火日历能使所有顶点都已激活的最早轮次。

对每个图阶 \(n\ge 1\)，满足 \(w_{\max}=3\) 的此类加权图是否都满足
\[
b_w(G)\le \left\lceil\sqrt{n w_{\max}}\right\rceil
\]
？

## 中文假设

从第 \(1\) 轮开始编号，初始时所有顶点均未激活。在第 \(t\) 轮，日历可以不选点火源，也可以选一个在该轮开始时尚未激活的顶点。源点选择与传播同时进行。源点在选中当轮激活，收到火的顶点在收到当轮激活。若顶点 \(v\) 在第 \(t\) 轮首次激活，它在第 \(t+w(v)\) 轮向所有邻居传播。顶点激活后一直保持激活。如果第 \(k\) 轮结束时所有顶点都已激活，日历就在第 \(k\) 轮或此前完成。

## 中文来源说明

Tianxing Yu，《顶点加权图燃烧猜想的否证及更紧的一般上界》，arXiv 2612.24508v1，第 5 节第 5.2 问，第 10 页，最大延迟固定为 3 的子问。
