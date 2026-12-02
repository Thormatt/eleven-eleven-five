# Linux environment for repro/reproduce.sh. Build context: a directory holding repo.bundle,
# a git bundle of the commit to test, so the container sees only committed files.
FROM ubuntu:24.04
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
      ca-certificates curl git python3 xz-utils zstd && rm -rf /var/lib/apt/lists/*
RUN useradd -m lean
USER lean
WORKDIR /home/lean
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none
ENV PATH=/home/lean/.elan/bin:$PATH
COPY --chown=lean repo.bundle /home/lean/repo.bundle
ARG COMMIT
RUN git clone -q /home/lean/repo.bundle src && cd src && git checkout -q "$COMMIT"
WORKDIR /home/lean/src
CMD ["repro/reproduce.sh", "/home/lean/logs"]
