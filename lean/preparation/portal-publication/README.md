# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Three- and six-dimensional zero-magic-gap subspaces of qubit and ququart systems

## Original statement

    For each of the three pairs $(d,n)\in\{(2,3),(2,4),(4,2)\}$ and for each $s\in\{3,6\}$, does there exist a complex-linear isometry $V:\mathbb C^{s}\to(\mathbb C^{d})^{\otimes n}$ whose Haar-averaged linear stabilizer entropy gap is exactly zero?
    
    Use the single-qudit Weyl–Heisenberg system on the input and the tensor product of the local Weyl–Heisenberg systems on the output. Write $M_S$ and $M_B$ for the corresponding linear stabilizer entropies. The required equality is
    $$
    \mathbb E_{\psi}\big[M_B(V\psi)-M_S(\psi)\big]=0,
    $$
    where $\psi$ is a Haar-distributed unit vector in $\mathbb C^s$.
    
    The six instances are the three- and six-dimensional subspaces reported numerically in the paper for three qubits, four qubits, and two ququarts. Each instance may use its own isometry. The paper computes a separate exact example in dimension three for two qubits, using their symmetric subspace.

## Source or original work

    Simone Cepollaro, Gianluca Cuffaro, Matthew B. Weiss, Stefano Cusumano, Alioscia Hamma, and Seth Lloyd. Stabilizer Entropy of Subspaces. December 2025 preprint, first version. Section Five, subsection A, Figure Three and the following discussion on pages fourteen and fifteen. Section Five, subsection B, closing paragraph on page sixteen. Section Nine, numerical patterns paragraph on page twenty-four.

## Definitions and assumptions

    For a local dimension $r$, let $\omega_r=\exp(2\pi i/r)$ and let $X_r|k\rangle=|k+1\bmod r\rangle$ and $Z_r|k\rangle=\omega_r^k|k\rangle$. The displacement with label $(a,b)\in(\mathbb Z/r\mathbb Z)^2$ is $D^{(r)}_{a,b}=\tau_r^{ab}X_r^a Z_r^b$, with $\tau_r=-\exp(\pi i/r)$ and canonical integer representatives for the exponents. The input uses $D^{(s)}_{a,b}$ and the output uses $D_{\mathbf a,\mathbf b}=\bigotimes_{j=1}^n D^{(d)}_{a_j,b_j}$, with $\mathbf a,\mathbf b\in(\mathbb Z/d\mathbb Z)^n$. Scalar phases cancel in the fourth powers of the absolute values. For either operator system on a space of dimension $D$, the linear stabilizer entropy of a unit vector $\phi$ is
    $$
    M(\phi)=1-\frac{1}{D}\sum_{\lambda}\left|\langle\phi,D_{\lambda}\phi\rangle\right|^4,
    $$
    where the sum uses one displacement for each label.
    
    For a closed form of the target, set
    $$
    A_s=\frac{1}{24\binom{s+3}{4}}\sum_{\sigma\in S_4}T_{\sigma},
    \qquad C_{\mathbf a,\mathbf b}=V^\dagger D_{\mathbf a,\mathbf b}V,
    $$
    where $T_{\sigma}$ permutes the four tensor factors of $(\mathbb C^s)^{\otimes4}$. The zero gap equation is equivalently
    $$
    \frac{1}{d^n}\sum_{\mathbf a,\mathbf b}
    \operatorname{tr}\!\left((C_{\mathbf a,\mathbf b}\otimes
    C_{\mathbf a,\mathbf b}^\dagger)^{\otimes2} A_s\right)
    =
    \begin{cases}
    3/5 & s=3,\\
    8/21 & s=6.
    \end{cases}
    $$
    The right-hand side is one minus the average intrinsic linear stabilizer entropy for a single qudit.

## Source attribution

Authors: Simone Cepollaro, Gianluca Cuffaro, Matthew B. Weiss, Stefano Cusumano, Alioscia Hamma, Seth Lloyd

Location: Section Five, subsection A, Figure Three and the following discussion on pages fourteen and fifteen. Section Five, subsection B, closing paragraph on page sixteen. Section Nine, numerical patterns paragraph on page twenty-four.

The authors report the six numerical instances and call for a theoretical explanation. This question asks for exact existence in those six instances. The authors also compute the zero gap of the three-dimensional symmetric subspace of two qubits in Section Seven, subsection B.

Previous manuscript commit: `4d5d7829a215c67e5be105d34b72a48302aaeb22`

## 中文题面

对三个参数对 $(d,n)\in\{(2,3),(2,4),(4,2)\}$ 中的每一对，以及 $s\in\{3,6\}$ 中的每个维数，是否存在一个复线性等距嵌入 $V:\mathbb C^{s}\to(\mathbb C^{d})^{\otimes n}$，使其 Haar 平均线性稳定子熵差精确等于零？

输入空间取单个量子系统的 Weyl–Heisenberg 算子，输出空间取各局部系统的 Weyl–Heisenberg 算子的张量积。分别以 $M_S$ 和 $M_B$ 表示相应的线性稳定子熵。所求等式为
$$
\mathbb E_{\psi}\big[M_B(V\psi)-M_S(\psi)\big]=0,
$$
其中 $\psi$ 是 $\mathbb C^s$ 中按 Haar 测度分布的单位向量。

六个案例对应论文对三量子比特、四量子比特和两个四能级系统的数值观察。每个案例可以选取各自的等距嵌入。论文另以两量子比特的三维对称子空间给出一个精确实例。
